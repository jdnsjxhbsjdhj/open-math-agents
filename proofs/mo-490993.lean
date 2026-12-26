import OMAStatements.S_mo_490993
import Mathlib.RingTheory.Etale.Pi

open CategoryTheory
open OMA.S_mo_490993

namespace Mo490993Disproof

/-! ### Section 1: Signs and degree casts -/

lemma paritySign_zero : paritySign ℚ 0 = 1 := if_pos rfl

lemma paritySign_one : paritySign ℚ 1 = -1 := if_neg (by omega)

lemma paritySign_eq_neg_one_zpow (p : ℤ) : paritySign ℚ p = (-1 : ℚ) ^ p := by
  unfold paritySign
  have h0 : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, p = 2 * m ∨ p = 2 * m + 1 :=
    ⟨p / 2, by omega⟩
  · rw [if_pos (by omega), zpow_mul]
    norm_num
  · rw [if_neg (by omega), zpow_add₀ h0, zpow_mul]
    norm_num

lemma paritySign_add (p q : ℤ) :
    paritySign ℚ (p + q) = paritySign ℚ p * paritySign ℚ q := by
  simp only [paritySign_eq_neg_one_zpow]
  exact zpow_add₀ (by norm_num) p q

lemma paritySign_sub (p q : ℤ) :
    paritySign ℚ (p - q) = paritySign ℚ p * paritySign ℚ q := by
  rw [sub_eq_add_neg, paritySign_add]
  congr 1
  unfold paritySign
  have : (-q) % 2 = 0 ↔ q % 2 = 0 := by omega
  by_cases h : q % 2 = 0
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (mt this.mp h), if_neg h]

lemma paritySign_mul_self (p : ℤ) : paritySign ℚ p * paritySign ℚ p = 1 := by
  rw [← paritySign_add]
  unfold paritySign
  rw [if_pos (by omega)]

lemma paritySign_smul_self {V : Type} [AddCommGroup V] [Module ℚ V] (p : ℤ) (v : V) :
    paritySign ℚ p • (paritySign ℚ p • v) = v := by
  rw [smul_smul, paritySign_mul_self, one_smul]

lemma koszulSign_zero_left (q : ℤ) : koszulSign ℚ 0 q = 1 := by
  simp [koszulSign, paritySign_zero]

lemma koszulSign_zero_right (p : ℤ) : koszulSign ℚ p 0 = 1 := by
  simp [koszulSign, paritySign_zero]

lemma koszulSign_comm (p q : ℤ) : koszulSign ℚ p q = koszulSign ℚ q p := by
  simp [koszulSign, mul_comm]

lemma koszulSign_add_left (p₁ p₂ q : ℤ) :
    koszulSign ℚ (p₁ + p₂) q = koszulSign ℚ p₁ q * koszulSign ℚ p₂ q := by
  simp [koszulSign, add_mul, paritySign_add]

lemma koszulSign_sub_left (p₁ p₂ q : ℤ) :
    koszulSign ℚ (p₁ - p₂) q = koszulSign ℚ p₁ q * koszulSign ℚ p₂ q := by
  simp [koszulSign, sub_mul, paritySign_sub]

lemma koszulSign_add_right (p q₁ q₂ : ℤ) :
    koszulSign ℚ p (q₁ + q₂) = koszulSign ℚ p q₁ * koszulSign ℚ p q₂ := by
  simp [koszulSign, mul_add, paritySign_add]

lemma koszulSign_sub_right (p q₁ q₂ : ℤ) :
    koszulSign ℚ p (q₁ - q₂) = koszulSign ℚ p q₁ * koszulSign ℚ p q₂ := by
  simp [koszulSign, mul_sub, paritySign_sub]

lemma koszulSign_one_left (q : ℤ) : koszulSign ℚ 1 q = paritySign ℚ q := by
  simp [koszulSign]

lemma koszulSign_one_right (p : ℤ) : koszulSign ℚ p 1 = paritySign ℚ p := by
  simp [koszulSign]

lemma koszulSign_mul_self (p q : ℤ) : koszulSign ℚ p q * koszulSign ℚ p q = 1 :=
  paritySign_mul_self (p * q)

@[simp] lemma degCast_self (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {n : ℤ} (h : n = n) (x : E n) : degCast ℚ E h x = x := rfl

lemma prod_degCast (E₁ E₂ : ℤ → Type) [∀ n, AddCommMonoid (E₁ n)] [∀ n, Module ℚ (E₁ n)]
    [∀ n, AddCommMonoid (E₂ n)] [∀ n, Module ℚ (E₂ n)] {a b : ℤ} (h : a = b) (w : E₁ a × E₂ a) :
    degCast ℚ (fun n => E₁ n × E₂ n) h w = (degCast ℚ E₁ h w.1, degCast ℚ E₂ h w.2) := by
  cases h; rfl

lemma degCast_rfl (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {n : ℤ} (x : E n) : degCast ℚ E (rfl : n = n) x = x := rfl

@[simp] lemma degCast_trans (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : E a) :
    degCast ℚ E h₂ (degCast ℚ E h₁ x) = degCast ℚ E (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

lemma degCast_injective (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {a b : ℤ} (h : a = b) : Function.Injective (degCast ℚ E h) := by
  cases h; exact Function.injective_id

lemma degCast_nat {E : ℤ → Type} [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {E' : ℤ → Type} [∀ n, AddCommGroup (E' n)] [∀ n, Module ℚ (E' n)]
    (F : ∀ n, E n →ₗ[ℚ] E' n) {a b : ℤ} (h : a = b) (x : E a) :
    F b (degCast ℚ E h x) = degCast ℚ E' h (F a x) := by
  cases h; rfl

@[simp] lemma degCast_self_cdga (B : ConnCDGA ℚ) {n : ℤ} (h : n = n) (x : B.deg n) :
    degCast ℚ B.deg h x = x := rfl

@[simp] lemma degCast_trans_cdga (B : ConnCDGA ℚ) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c)
    (x : B.deg a) :
    degCast ℚ B.deg h₂ (degCast ℚ B.deg h₁ x) = degCast ℚ B.deg (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

lemma cdga_d_degCast (B : ConnCDGA ℚ) {a b : ℤ} (h : a = b) (x : B.deg a) :
    B.d b (degCast ℚ B.deg h x) = degCast ℚ B.deg (congrArg (· - 1) h) (B.d a x) := by
  cases h; rfl

lemma cdga_d_zero (B : ConnCDGA ℚ) (x : B.deg 0) : B.d 0 x = 0 :=
  @Subsingleton.elim _ (B.connective (-1) (by omega)) _ _

lemma cdga_d_one (B : ConnCDGA ℚ) : B.d 0 B.one = 0 :=
  cdga_d_zero B B.one

lemma cdga_d_act0 (B : ConnCDGA ℚ) (n : ℤ) (r : B.deg 0) (x : B.deg n) :
    B.d n (act0 B n r x) = act0 B (n - 1) r (B.d n x) := by
  change B.d n (degCast ℚ B.deg (zero_add n) (B.mul 0 n r x)) =
    degCast ℚ B.deg (zero_add (n - 1)) (B.mul 0 (n - 1) r (B.d n x))
  rw [cdga_d_degCast, B.d_mul, cdga_d_zero]
  simp [paritySign_zero]

lemma cdga_act0_one (B : ConnCDGA ℚ) (n : ℤ) (x : B.deg n) :
    act0 B n B.one x = x := B.one_mul n x

lemma cdga_act0_mul (B : ConnCDGA ℚ) (n : ℤ) (r s : B.deg 0) (x : B.deg n) :
    act0 B n (r * s) x = act0 B n r (act0 B n s x) := by
  have h := congrArg (degCast ℚ B.deg ((zero_add (0 + n)).trans (zero_add n)))
    (B.mul_assoc 0 0 n r s x)
  simp only [degCast_trans] at h
  have hr : ∀ {a b : ℤ} (hab : a = b) (u : B.deg a),
      degCast ℚ B.deg ((congrArg (0 + ·) hab).trans (zero_add b)) (B.mul 0 a r u) =
        act0 B b r (degCast ℚ B.deg hab u) := by
    intro a b hab u; cases hab; rfl
  exact h.trans (hr (zero_add n) (B.mul 0 n s x))

lemma cdga_act0_degCast (B : ConnCDGA ℚ) {a b : ℤ} (h : a = b) (r : B.deg 0) (x : B.deg a) :
    act0 B b r (degCast ℚ B.deg h x) = degCast ℚ B.deg h (act0 B a r x) := by
  cases h; rfl

lemma cdga_mul_act0_right (B : ConnCDGA ℚ) (p q : ℤ) (r : B.deg 0) (a : B.deg p) (b : B.deg q) :
    B.mul p q a (act0 B q r b) = act0 B (p + q) r (B.mul p q a b) := by
  have h1 : ∀ {u v : ℤ} (huv : u = v) (y : B.deg u),
      B.mul p v a (degCast ℚ B.deg huv y) =
        degCast ℚ B.deg (congrArg (p + ·) huv) (B.mul p u a y) := by
    intro u v huv y; cases huv; rfl
  rw [show act0 B q r b = degCast ℚ B.deg (zero_add q) (B.mul 0 q r b) from rfl, h1]
  rw [← B.mul_assoc p 0 q a r b, degCast_trans]
  rw [B.mul_comm_graded p 0 a r, koszulSign_zero_right, one_smul]
  have h2 : ∀ {u v : ℤ} (huv : u = v) (x : B.deg u),
      B.mul v q (degCast ℚ B.deg huv x) b =
        degCast ℚ B.deg (congrArg (· + q) huv) (B.mul u q x b) := by
    intro u v huv x; cases huv; rfl
  rw [h2, degCast_trans]
  have h3 := congrArg (degCast ℚ B.deg (zero_add (p + q))) (B.mul_assoc 0 p q r a b)
  rw [degCast_trans] at h3
  exact h3

/-! ### Section 2: Counterexample rings and connective `ℚ`-cdgas `fEx : Hom AEx BEx` -/

abbrev R : Type := MvPolynomial (Fin 2) ℚ

noncomputable def xR : R := MvPolynomial.X 0
noncomputable def yR : R := MvPolynomial.X 1

noncomputable abbrev ev0 : R →+* ℚ := MvPolynomial.constantCoeff

@[simp] lemma ev0_xR : ev0 xR = 0 := MvPolynomial.constantCoeff_X (R := ℚ) (0 : Fin 2)
@[simp] lemma ev0_yR : ev0 yR = 0 := MvPolynomial.constantCoeff_X (R := ℚ) (1 : Fin 2)

lemma xR_ne_zero : xR ≠ 0 := MvPolynomial.X_ne_zero (0 : Fin 2)
lemma yR_ne_zero : yR ≠ 0 := MvPolynomial.X_ne_zero (1 : Fin 2)

abbrev Rx : Type := Localization.Away xR
abbrev Ry : Type := Localization.Away yR
abbrev S : Type := Rx × Ry

noncomputable def ιS : R →ₐ[ℚ] S :=
  (IsScalarTower.toAlgHom ℚ R Rx).prod (IsScalarTower.toAlgHom ℚ R Ry)

/-- Square-zero connective `ℚ`-cdga `AEx = ℚ[x, y] ⊕ (ℚ[x, y]/(x, y))[1]` with `d = 0`. -/
abbrev AExDeg : ℤ → Type
  | Int.ofNat 0 => R
  | Int.ofNat 1 => ℚ
  | Int.ofNat (_ + 2) => PUnit
  | Int.negSucc _ => PUnit

noncomputable instance instAExGrp (n : ℤ) : AddCommGroup (AExDeg n) :=
  match n with
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup R)
  | Int.ofNat 1 => inferInstanceAs (AddCommGroup ℚ)
  | Int.ofNat (_ + 2) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instAExMod (n : ℤ) : Module ℚ (AExDeg n) :=
  match n with
  | Int.ofNat 0 => inferInstanceAs (Module ℚ R)
  | Int.ofNat 1 => inferInstanceAs (Module ℚ ℚ)
  | Int.ofNat (_ + 2) => inferInstanceAs (Module ℚ PUnit)
  | Int.negSucc _ => inferInstanceAs (Module ℚ PUnit)

lemma aex_subsingleton_deg {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Subsingleton (AExDeg n) := by
  match n with
  | Int.ofNat 0 => exact absurd rfl h0
  | Int.ofNat 1 => exact absurd rfl h1
  | Int.ofNat (_ + 2) => exact inferInstanceAs (Subsingleton PUnit)
  | Int.negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

noncomputable def aexMul (p q : ℤ) : AExDeg p →ₗ[ℚ] AExDeg q →ₗ[ℚ] AExDeg (p + q) :=
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => LinearMap.mul ℚ R
  | Int.ofNat 0, Int.ofNat 1 =>
    { toFun := fun (r : R) =>
        ({ toFun := fun (c : ℚ) => (ev0 r * c : ℚ)
           map_add' := fun c₁ c₂ => mul_add (ev0 r) c₁ c₂
           map_smul' := fun a c => by dsimp; ring } : AExDeg 1 →ₗ[ℚ] AExDeg (0 + 1))
      map_add' := fun r₁ r₂ => LinearMap.ext fun (c : ℚ) => by
        change ev0 (r₁ + r₂) * c = ev0 r₁ * c + ev0 r₂ * c; rw [map_add, add_mul]
      map_smul' := fun a (r : R) => LinearMap.ext fun (c : ℚ) => by
        change ev0 (a • r) * c = a * (ev0 r * c)
        rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
          MvPolynomial.constantCoeff_C, mul_assoc] }
  | Int.ofNat 1, Int.ofNat 0 =>
    { toFun := fun (c : ℚ) =>
        ({ toFun := fun (r : R) => (c * ev0 r : ℚ)
           map_add' := fun r₁ r₂ => by change c * ev0 (r₁ + r₂) = _; rw [map_add, mul_add]
           map_smul' := fun a (r : R) => by
             change c * ev0 (a • r) = a * (c * ev0 r)
             rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
               MvPolynomial.constantCoeff_C]; ring } :
          AExDeg 0 →ₗ[ℚ] AExDeg (1 + 0))
      map_add' := fun c₁ c₂ => LinearMap.ext fun (r : R) => add_mul c₁ c₂ (ev0 r)
      map_smul' := fun a (c : ℚ) => LinearMap.ext fun (r : R) => mul_assoc a c (ev0 r) }
  | Int.ofNat 0, Int.ofNat (_ + 2) => 0
  | Int.ofNat 0, Int.negSucc _ => 0
  | Int.ofNat 1, Int.ofNat (_ + 1) => 0
  | Int.ofNat 1, Int.negSucc _ => 0
  | Int.ofNat (_ + 2), _ => 0
  | Int.negSucc _, _ => 0

noncomputable def AEx : ConnCDGA ℚ where
  deg := AExDeg
  connective n hn := aex_subsingleton_deg (by omega) (by omega)
  d _ := 0
  d_sq _ _ := rfl
  one := (1 : R)
  mul := aexMul
  one_mul p x := by
    match p with
    | Int.ofNat 0 => exact one_mul (x : R)
    | Int.ofNat 1 => change ev0 1 * (x : ℚ) = x; rw [map_one, one_mul]
    | Int.ofNat (_ + 2) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  mul_one p x := by
    match p with
    | Int.ofNat 0 => exact mul_one (x : R)
    | Int.ofNat 1 => change (x : ℚ) * ev0 1 = x; rw [map_one, mul_one]
    | Int.ofNat (_ + 2) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  mul_assoc p q r x y z := by
    by_cases hpq : p + q + r = 0
    · by_cases hp : p = 0
      · by_cases hq : q = 0
        · have hr : r = 0 := by omega
          subst hp; subst hq; subst hr
          exact mul_assoc x y z
        · have h1 : (p = 0 ∧ q = 1 ∧ r = -1) ∨ (q ≠ 0 ∧ q ≠ 1) ∨ (r ≠ 0 ∧ r ≠ 1) := by omega
          rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨hq0, hq1⟩ | ⟨hr0, hr1⟩
          · have hz : z = 0 := @Subsingleton.elim _ (aex_subsingleton_deg (by omega) (by omega)) _ _
            simp [hz]
          · have hy : y = 0 := @Subsingleton.elim _ (aex_subsingleton_deg hq0 hq1) _ _
            simp [hy]
          · have hz : z = 0 := @Subsingleton.elim _ (aex_subsingleton_deg hr0 hr1) _ _
            simp [hz]
      · by_cases hp1 : p = 1
        · subst hp1
          have hqr : (q ≠ 0 ∧ q ≠ 1) ∨ (r ≠ 0 ∧ r ≠ 1) := by omega
          rcases hqr with ⟨hq0, hq1⟩ | ⟨hr0, hr1⟩
          · have hy : y = 0 := @Subsingleton.elim _ (aex_subsingleton_deg hq0 hq1) _ _
            simp [hy]
          · have hz : z = 0 := @Subsingleton.elim _ (aex_subsingleton_deg hr0 hr1) _ _
            simp [hz]
        · have hx : x = 0 := @Subsingleton.elim _ (aex_subsingleton_deg hp hp1) _ _
          simp [hx]
    · by_cases hpq1 : p + q + r = 1
      · have hcases :
            (p = 0 ∧ q = 0 ∧ r = 1) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 0) ∨
            (p ≠ 0 ∧ p ≠ 1) ∨ (q ≠ 0 ∧ q ≠ 1) ∨ (r ≠ 0 ∧ r ≠ 1) := by omega
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · change ev0 (x * y) * z = ev0 x * (ev0 y * z); simp [mul_assoc]
        · change (ev0 x * y) * ev0 z = ev0 x * (y * ev0 z); ring
        · change (x * ev0 y) * ev0 z = x * ev0 (y * z); simp [mul_assoc]
        · have hx : x = 0 := @Subsingleton.elim _ (aex_subsingleton_deg h0 h1) _ _
          simp [hx]
        · have hy : y = 0 := @Subsingleton.elim _ (aex_subsingleton_deg h0 h1) _ _
          simp [hy]
        · have hz : z = 0 := @Subsingleton.elim _ (aex_subsingleton_deg h0 h1) _ _
          simp [hz]
      · exact @Subsingleton.elim _ (aex_subsingleton_deg (by omega) (by omega)) _ _
  mul_comm_graded p q x y := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq
        change x * y = koszulSign ℚ 0 0 • (y * x)
        rw [koszulSign_zero_left, one_smul, mul_comm]
      · have hne : (p ≠ 0 ∧ p ≠ 1) ∨ (q ≠ 0 ∧ q ≠ 1) := by omega
        rcases hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hx : x = 0 := @Subsingleton.elim _ (aex_subsingleton_deg ha hb) _ _
          simp [hx]
        · have hy : y = 0 := @Subsingleton.elim _ (aex_subsingleton_deg ha hb) _ _
          simp [hy]
    · by_cases h1 : p + q = 1
      · have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
            (p ≠ 0 ∧ p ≠ 1) ∨ (q ≠ 0 ∧ q ≠ 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · change ev0 x * y = koszulSign ℚ 0 1 • (y * ev0 x)
          rw [koszulSign_zero_left, one_smul, mul_comm]
        · change x * ev0 y = koszulSign ℚ 1 0 • (ev0 y * x)
          rw [koszulSign_zero_right, one_smul, mul_comm]
        · have hx : x = 0 := @Subsingleton.elim _ (aex_subsingleton_deg ha hb) _ _
          simp [hx]
        · have hy : y = 0 := @Subsingleton.elim _ (aex_subsingleton_deg ha hb) _ _
          simp [hy]
      · exact @Subsingleton.elim _ (aex_subsingleton_deg h0 h1) _ _
  d_mul p q x y := by simp

/-- Discrete connective `ℚ`-cdga `BEx` concentrated in degree `0` with ring `S = Rx × Ry`. -/
abbrev BExDeg : ℤ → Type
  | Int.ofNat 0 => S
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc _ => PUnit

noncomputable instance instBExGrp (n : ℤ) : AddCommGroup (BExDeg n) :=
  match n with
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup S)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instBExMod (n : ℤ) : Module ℚ (BExDeg n) :=
  match n with
  | Int.ofNat 0 => inferInstanceAs (Module ℚ S)
  | Int.ofNat (_ + 1) => inferInstanceAs (Module ℚ PUnit)
  | Int.negSucc _ => inferInstanceAs (Module ℚ PUnit)

lemma aex_subsingleton {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Subsingleton (AEx.deg n) :=
  aex_subsingleton_deg h0 h1

lemma bex_subsingleton_deg {n : ℤ} (h0 : n ≠ 0) : Subsingleton (BExDeg n) := by
  match n with
  | Int.ofNat 0 => exact absurd rfl h0
  | Int.ofNat (_ + 1) => exact inferInstanceAs (Subsingleton PUnit)
  | Int.negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

noncomputable def bexMul (p q : ℤ) : BExDeg p →ₗ[ℚ] BExDeg q →ₗ[ℚ] BExDeg (p + q) :=
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => LinearMap.mul ℚ S
  | Int.ofNat 0, Int.ofNat (_ + 1) => 0
  | Int.ofNat 0, Int.negSucc _ => 0
  | Int.ofNat (_ + 1), _ => 0
  | Int.negSucc _, _ => 0

noncomputable def BEx : ConnCDGA ℚ where
  deg := BExDeg
  connective n hn := bex_subsingleton_deg (by omega)
  d _ := 0
  d_sq _ _ := rfl
  one := (1 : S)
  mul := bexMul
  one_mul p x := by
    match p with
    | Int.ofNat 0 => exact one_mul (x : S)
    | Int.ofNat (_ + 1) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  mul_one p x := by
    match p with
    | Int.ofNat 0 => exact mul_one (x : S)
    | Int.ofNat (_ + 1) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  mul_assoc p q r x y z := by
    by_cases h0 : p + q + r = 0
    · by_cases hp : p = 0
      · by_cases hq : q = 0
        · have hr : r = 0 := by omega
          subst hp; subst hq; subst hr
          exact mul_assoc x y z
        · have hy : y = 0 := @Subsingleton.elim _ (bex_subsingleton_deg hq) _ _
          simp [hy]
      · have hx : x = 0 := @Subsingleton.elim _ (bex_subsingleton_deg hp) _ _
        simp [hx]
    · exact @Subsingleton.elim _ (bex_subsingleton_deg (by omega)) _ _
  mul_comm_graded p q x y := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq
        change x * y = koszulSign ℚ 0 0 • (y * x)
        rw [koszulSign_zero_left, one_smul, mul_comm]
      · have hx : x = 0 := @Subsingleton.elim _ (bex_subsingleton_deg hp) _ _
        simp [hx]
    · exact @Subsingleton.elim _ (bex_subsingleton_deg h0) _ _
  d_mul _ _ _ _ := by simp

lemma bex_subsingleton {n : ℤ} (h0 : n ≠ 0) : Subsingleton (BEx.deg n) :=
  bex_subsingleton_deg h0

noncomputable def fExFun (n : ℤ) : AEx.deg n →ₗ[ℚ] BEx.deg n :=
  match n with
  | Int.ofNat 0 => ιS.toLinearMap
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

noncomputable def fEx : Hom AEx BEx where
  f := fExFun
  map_d _ _ := by
    change fExFun _ 0 = 0
    exact map_zero _
  map_one := ιS.map_one
  map_mul p q x y := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq
        exact ιS.map_mul x y
      · by_cases hq : q = 0
        · exact @Subsingleton.elim _ (bex_subsingleton (by omega)) _ _
        · have hfx : fExFun p x = 0 := by
            match p with
            | Int.ofNat 0 => exact absurd rfl hp
            | Int.ofNat (_ + 1) => rfl
            | Int.negSucc _ => rfl
          have hax : aexMul p q x y = 0 := by
            match p, q with
            | Int.ofNat 0, _ => exact absurd rfl hp
            | _, Int.ofNat 0 => exact absurd rfl hq
            | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
            | Int.ofNat 1, Int.negSucc _ => rfl
            | Int.ofNat (_ + 2), _ => rfl
            | Int.negSucc _, _ => rfl
          have hl : fExFun (p + q) (AEx.mul p q x y) = 0 := by
            change fExFun (p + q) (aexMul p q x y) = 0
            rw [hax]; exact (fExFun (p + q)).map_zero
          have hr : BEx.mul p q (fExFun p x) (fExFun q y) = 0 := by
            rw [hfx, (BEx.mul p q).map_zero, LinearMap.zero_apply]
          exact hl.trans hr.symm
    · exact @Subsingleton.elim _ (bex_subsingleton h0) _ _

/-! ### Section 3: `fEx` is derived etale (`IsEtale fEx`) -/

noncomputable def pi0EquivOfD1Zero {C : ConnCDGA ℚ} (hd : C.d 1 = 0) : C.deg 0 ≃ₐ[ℚ] pi0 C :=
  AlgEquiv.ofBijective (Ideal.Quotient.mkₐ ℚ (bdry0Ideal C))
    ⟨fun x y hxy => by
        have hmem : x - y ∈ bdry0Ideal C := Ideal.Quotient.eq.mp hxy
        rcases hmem with ⟨w, hw⟩
        have h0 : C.bdry 0 w = 0 := by simp [ConnCDGA.bdry, hd]
        exact sub_eq_zero.mp (hw.symm.trans h0),
      Ideal.Quotient.mk_surjective⟩

noncomputable def pi0AExEquiv : R ≃ₐ[ℚ] pi0 AEx :=
  let e := pi0EquivOfD1Zero (C := AEx) rfl
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := e.map_mul'
    map_add' := e.map_add'
    commutes' := fun c => by
      have heq : algebraMap ℚ R c = @algebraMap ℚ (AEx.deg 0) _ _ (deg0Algebra AEx) c :=
        (Algebra.algebraMap_eq_smul_one c).trans
          (@Algebra.algebraMap_eq_smul_one ℚ (AEx.deg 0) _ _ (deg0Algebra AEx) c).symm
      exact (congrArg e heq).trans (e.commutes c) }

noncomputable def pi0BExEquiv : S ≃ₐ[ℚ] pi0 BEx :=
  let e := pi0EquivOfD1Zero (C := BEx) rfl
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := e.map_mul'
    map_add' := e.map_add'
    commutes' := fun c => by
      have heq : algebraMap ℚ S c = @algebraMap ℚ (BEx.deg 0) _ _ (deg0Algebra BEx) c :=
        (Algebra.algebraMap_eq_smul_one c).trans
          (@Algebra.algebraMap_eq_smul_one ℚ (BEx.deg 0) _ _ (deg0Algebra BEx) c).symm
      exact (congrArg e heq).trans (e.commutes c) }

lemma pi0Map_fEx_apply (r : R) : pi0Map fEx (pi0AExEquiv r) = pi0BExEquiv (ιS r) := rfl

lemma etale_pi0_fEx :
    letI : Algebra (pi0 AEx) (pi0 BEx) := (pi0Map fEx).toRingHom.toAlgebra
    Algebra.Etale (pi0 AEx) (pi0 BEx) := by
  letI : Algebra (pi0 AEx) (pi0 BEx) := (pi0Map fEx).toRingHom.toAlgebra
  let fam : Bool → Type := fun b => if b then Rx else Ry
  letI : ∀ b, CommRing (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  letI : ∀ b, Algebra R (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  haveI : ∀ b, Algebra.Etale R (fam b) := fun b => by
    cases b <;> dsimp [fam] <;> infer_instance
  haveI : Algebra.Etale R (∀ b : Bool, fam b) := inferInstance
  letI algRS : Algebra R S := ιS.toAlgebra
  let eProd : (∀ b : Bool, fam b) ≃ₐ[R] S :=
    { toFun := fun u => (u true, u false)
      invFun := fun s b => match b with | true => s.1 | false => s.2
      left_inv := fun u => by ext b; cases b <;> rfl
      right_inv := fun s => by cases s; rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  haveI hEtS : @Algebra.Etale R S _ _ algRS := Algebra.Etale.of_equiv eProd
  letI algAR : Algebra (pi0 AEx) R := pi0AExEquiv.symm.toRingHom.toAlgebra
  letI algAS : Algebra (pi0 AEx) S := (ιS.toRingHom.comp pi0AExEquiv.symm.toRingHom).toAlgebra
  haveI hT : @IsScalarTower (pi0 AEx) R S algAR.toSMul algRS.toSMul algAS.toSMul :=
    @IsScalarTower.of_algebraMap_eq' (pi0 AEx) R S _ _ _ algAR algRS algAS rfl
  let eA : pi0 AEx ≃ₐ[pi0 AEx] R :=
    { pi0AExEquiv.symm.toRingEquiv with commutes' := fun _ => rfl }
  haveI hEtR : @Algebra.Etale (pi0 AEx) R _ _ algAR := Algebra.Etale.of_equiv eA
  haveI hEtAS : @Algebra.Etale (pi0 AEx) S _ _ algAS :=
    @Algebra.Etale.comp (pi0 AEx) R S _ _ algAR _ algAS algRS hT hEtR hEtS
  let eB : S ≃ₐ[pi0 AEx] pi0 BEx :=
    { pi0BExEquiv.toRingEquiv with
      commutes' := fun z => by
        obtain ⟨r, rfl⟩ := pi0AExEquiv.surjective z
        change pi0BExEquiv (ιS (pi0AExEquiv.symm (pi0AExEquiv r))) = pi0Map fEx (pi0AExEquiv r)
        rw [pi0AExEquiv.symm_apply_apply, pi0Map_fEx_apply] }
  exact Algebra.Etale.of_equiv eB

lemma pi_mk_bijective_of_d_zero {C : ConnCDGA ℚ} {n : ℕ}
    (hdn : C.d n = 0) (hdn1 : C.d ((n : ℤ) + 1) = 0) :
    Function.Bijective (fun x : C.deg n =>
      (Submodule.Quotient.mk ⟨x, by simp [hdn]⟩ : pi C n)) := by
  refine ⟨fun x y hxy => ?_, fun q => ?_⟩
  · have hmem := (Submodule.Quotient.eq _).mp hxy
    rcases hmem with ⟨w, hw⟩
    have h0 : C.bdry n w = 0 := by simp [ConnCDGA.bdry, hdn1]
    exact sub_eq_zero.mp (hw.symm.trans h0)
  · refine Quotient.inductionOn' q fun x => ⟨x.1, ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

lemma bijective_piBaseChange_fEx (n : ℕ) : Function.Bijective (piBaseChange fEx n) := by
  letI : Algebra (pi0 AEx) (pi0 BEx) := (pi0Map fEx).toRingHom.toAlgebra
  let pSub (C : ConnCDGA ℚ) (m : ℕ) : Submodule ℚ (LinearMap.ker (C.d m)) :=
    (LinearMap.range (C.bdry m)).comap (LinearMap.ker (C.d m)).subtype
  match n with
  | 0 =>
    let mkA : R → pi AEx 0 := fun r => Submodule.Quotient.mk (p := pSub AEx 0) ⟨r, rfl⟩
    let mkB : S → pi BEx 0 := fun s => Submodule.Quotient.mk (p := pSub BEx 0) ⟨s, rfl⟩
    have hmkA : Function.Bijective mkA := pi_mk_bijective_of_d_zero (C := AEx) (n := 0) rfl rfl
    have hmkB : Function.Bijective mkB := pi_mk_bijective_of_d_zero (C := BEx) (n := 0) rfl rfl
    have hinv : ∀ b : pi0 BEx, piBaseChange fEx 0 (b ⊗ₜ[pi0 AEx] mkA 1) =
        mkB (pi0BExEquiv.symm b) := by
      intro b
      obtain ⟨s, rfl⟩ := pi0BExEquiv.surjective b
      have hs : pi0BExEquiv.symm (pi0BExEquiv s) = s := pi0BExEquiv.symm_apply_apply s
      rw [hs]
      change pi0BExEquiv s • piMap fEx 0 (mkA 1) = mkB s
      have h1 : piMap fEx 0 (mkA 1) = mkB 1 :=
        congrArg (Submodule.Quotient.mk (p := pSub BEx 0)) (Subtype.ext ιS.map_one)
      rw [h1]
      exact congrArg (Submodule.Quotient.mk (p := pSub BEx 0)) (Subtype.ext (mul_one s))
    have htmul : ∀ (b : pi0 BEx) (z : pi AEx 0),
        b ⊗ₜ[pi0 AEx] z = (b * pi0Map fEx (pi0AExEquiv (Function.surjInv hmkA.2 z))) ⊗ₜ mkA 1 := by
      intro b z
      set r : R := Function.surjInv hmkA.2 z
      have hr : mkA r = z := Function.surjInv_eq hmkA.2 z
      have hsm : pi0AExEquiv r • mkA 1 = z := by
        rw [← hr]
        exact congrArg (Submodule.Quotient.mk (p := pSub AEx 0)) (Subtype.ext (mul_one r))
      conv_lhs => rw [← hsm]
      rw [TensorProduct.tmul_smul]
      exact congrArg (· ⊗ₜ[pi0 AEx] mkA 1) (mul_comm (pi0Map fEx (pi0AExEquiv r)) b)
    refine ⟨fun t₁ t₂ h => ?_, fun y => ?_⟩
    · have hred : ∀ t : TensorProduct (pi0 AEx) (pi0 BEx) (pi AEx 0),
          ∃ b : pi0 BEx, t = b ⊗ₜ[pi0 AEx] mkA 1 := by
        intro t
        refine TensorProduct.induction_on t ⟨0, by simp⟩ (fun b z => ⟨_, htmul b z⟩) ?_
        rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        exact ⟨b₁ + b₂, (TensorProduct.add_tmul b₁ b₂ (mkA 1)).symm⟩
      rcases hred t₁ with ⟨b₁, rfl⟩
      rcases hred t₂ with ⟨b₂, rfl⟩
      rw [hinv, hinv] at h
      rw [pi0BExEquiv.symm.injective (hmkB.1 h)]
    · obtain ⟨s, rfl⟩ := hmkB.2 y
      exact ⟨pi0BExEquiv s ⊗ₜ mkA 1,
        (hinv (pi0BExEquiv s)).trans (congrArg mkB (pi0BExEquiv.symm_apply_apply s))⟩
  | 1 =>
    have hsubB : Subsingleton (pi BEx 1) := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨a, rfl⟩ := (pi_mk_bijective_of_d_zero (C := BEx) (n := 1) rfl rfl).2 u
      obtain ⟨b, rfl⟩ := (pi_mk_bijective_of_d_zero (C := BEx) (n := 1) rfl rfl).2 v
      exact congrArg (Submodule.Quotient.mk (p := pSub BEx 1))
        (Subtype.ext (@Subsingleton.elim _ (bex_subsingleton (n := 1) (by omega)) a b))
    have hzero : ∀ t : TensorProduct (pi0 AEx) (pi0 BEx) (pi AEx 1), t = 0 := by
      intro t
      refine TensorProduct.induction_on t rfl (fun b z => ?_) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
      obtain ⟨⟨u, v⟩, rfl⟩ := pi0BExEquiv.surjective b
      have hsplit : pi0BExEquiv (u, v) = pi0BExEquiv (u, 0) + pi0BExEquiv (0, v) := by
        rw [← map_add]; simp
      rw [hsplit, TensorProduct.add_tmul]
      have hkillR : ∀ (a : R), ev0 a = 0 → pi0AExEquiv a • z = 0 := by
        intro a ha
        obtain ⟨c, rfl⟩ := (pi_mk_bijective_of_d_zero (C := AEx) (n := 1) rfl rfl).2 z
        refine congrArg (Submodule.Quotient.mk (p := pSub AEx 1)) (Subtype.ext ?_)
        change ev0 a * (show ℚ from c) = 0
        rw [ha, zero_mul]
      have hx : pi0BExEquiv (u, 0) ⊗ₜ[pi0 AEx] z = 0 := by
        have hfac : pi0BExEquiv (u, 0) =
            pi0AExEquiv xR • pi0BExEquiv (IsLocalization.Away.invSelf xR * u, 0) := by
          change pi0BExEquiv (u, 0) =
            pi0Map fEx (pi0AExEquiv xR) * pi0BExEquiv (IsLocalization.Away.invSelf xR * u, 0)
          rw [pi0Map_fEx_apply, ← map_mul]
          congr 1; apply Prod.ext
          · change u = algebraMap R Rx xR * (IsLocalization.Away.invSelf xR * u)
            rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
          · change (0 : Ry) = algebraMap R Ry xR * 0; rw [mul_zero]
        rw [hfac, TensorProduct.smul_tmul, hkillR xR ev0_xR, TensorProduct.tmul_zero]
      have hy : pi0BExEquiv (0, v) ⊗ₜ[pi0 AEx] z = 0 := by
        have hfac : pi0BExEquiv (0, v) =
            pi0AExEquiv yR • pi0BExEquiv (0, IsLocalization.Away.invSelf yR * v) := by
          change pi0BExEquiv (0, v) =
            pi0Map fEx (pi0AExEquiv yR) * pi0BExEquiv (0, IsLocalization.Away.invSelf yR * v)
          rw [pi0Map_fEx_apply, ← map_mul]
          congr 1; apply Prod.ext
          · change (0 : Rx) = algebraMap R Rx yR * 0; rw [mul_zero]
          · change v = algebraMap R Ry yR * (IsLocalization.Away.invSelf yR * v)
            rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
        rw [hfac, TensorProduct.smul_tmul, hkillR yR ev0_yR, TensorProduct.tmul_zero]
      rw [hx, hy, add_zero]
    exact ⟨fun t₁ t₂ _ => (hzero t₁).trans (hzero t₂).symm,
      fun y => ⟨0, @Subsingleton.elim _ hsubB _ y⟩⟩
  | m + 2 =>
    have hsubA : Subsingleton (pi AEx (m + 2)) := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨a, rfl⟩ := (pi_mk_bijective_of_d_zero (C := AEx) (n := m + 2) rfl rfl).2 u
      obtain ⟨b, rfl⟩ := (pi_mk_bijective_of_d_zero (C := AEx) (n := m + 2) rfl rfl).2 v
      exact congrArg (Submodule.Quotient.mk (p := pSub AEx (m + 2)))
        (Subtype.ext (@Subsingleton.elim _
          (aex_subsingleton (n := ((m + 2 : ℕ) : ℤ)) (by omega) (by omega)) a b))
    have hsubB : Subsingleton (pi BEx (m + 2)) := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨a, rfl⟩ := (pi_mk_bijective_of_d_zero (C := BEx) (n := m + 2) rfl rfl).2 u
      obtain ⟨b, rfl⟩ := (pi_mk_bijective_of_d_zero (C := BEx) (n := m + 2) rfl rfl).2 v
      exact congrArg (Submodule.Quotient.mk (p := pSub BEx (m + 2)))
        (Subtype.ext (@Subsingleton.elim _
          (bex_subsingleton (n := ((m + 2 : ℕ) : ℤ)) (by omega)) a b))
    exact ⟨fun _ _ _ => @Subsingleton.elim _
        (by
          refine ⟨fun t₁ t₂ => ?_⟩
          have hz : ∀ t : TensorProduct (pi0 AEx) (pi0 BEx) (pi AEx (m + 2)), t = 0 := fun t =>
            TensorProduct.induction_on t rfl
              (fun b z => by rw [@Subsingleton.elim _ hsubA z 0, TensorProduct.tmul_zero])
              (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
          exact (hz t₁).trans (hz t₂).symm) _ _,
      fun y => ⟨0, @Subsingleton.elim _ hsubB _ y⟩⟩

lemma isEtale_fEx : IsEtale fEx := ⟨etale_pi0_fEx, bijective_piBaseChange_fEx⟩

/-! ### Section 4: `pi0Map fEx` is an effective monomorphism of commutative `ℚ`-algebras -/

lemma xR_dvd_of_eval_zero (p : R)
    (hp : MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] p = 0) : xR ∣ p := by
  let φ : R →+* Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
  classical
  have hdecomp : p =
      (∑ d ∈ p.support.filter (fun d => d 0 = 0), MvPolynomial.monomial d (p.coeff d)) +
      (∑ d ∈ p.support.filter (fun d => d 0 ≠ 0), MvPolynomial.monomial d (p.coeff d)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact p.as_sum
  have hdvd2 : xR ∣
      ∑ d ∈ p.support.filter (fun d => d 0 ≠ 0), MvPolynomial.monomial d (p.coeff d) := by
    refine Finset.dvd_sum fun d hd => ?_
    have hd0 : 1 ≤ d 0 := by
      have := (Finset.mem_filter.mp hd).2; omega
    let d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
    have hdd : Finsupp.single 0 1 + d' = d := by
      ext i; fin_cases i
      · simp [d']; omega
      · simp [d']
    refine ⟨MvPolynomial.monomial d' (p.coeff d), ?_⟩
    rw [xR, MvPolynomial.X, MvPolynomial.monomial_mul, hdd, one_mul]
  have hphi2 : φ (∑ d ∈ p.support.filter (fun d => d 0 ≠ 0),
      MvPolynomial.monomial d (p.coeff d)) = 0 := by
    rcases hdvd2 with ⟨q, hq⟩
    rw [hq, map_mul]
    have hx0 : φ xR = 0 := by simp [φ, xR]
    rw [hx0, zero_mul]
  have hphi1 : φ (∑ d ∈ p.support.filter (fun d => d 0 = 0),
      MvPolynomial.monomial d (p.coeff d)) = 0 := by
    have := congrArg φ hdecomp
    rw [hp, map_add, hphi2, add_zero] at this
    exact this.symm
  have hzero1 : ∑ d ∈ p.support.filter (fun d => d 0 = 0),
      MvPolynomial.monomial d (p.coeff d) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd0 : d 0 = 0 := (Finset.mem_filter.mp hd).2
    have hmon : ∀ e : Fin 2 →₀ ℕ, e 0 = 0 →
        φ (MvPolynomial.monomial e (p.coeff e)) = Polynomial.monomial (e 1) (p.coeff e) := by
      intro e he0
      have he : e = Finsupp.single 1 (e 1) := by
        ext i; fin_cases i <;> simp [he0]
      conv_lhs => rw [he]
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_single_index]; swap; · exact pow_zero _
      change Polynomial.C (p.coeff (Finsupp.single 1 (e 1))) * Polynomial.X ^ e 1 = _
      rw [← he, Polynomial.C_mul_X_pow_eq_monomial]
    have hc := congrArg (fun f : Polynomial ℚ => f.coeff (d 1)) hphi1
    simp only [map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single d] at hc
    · rw [hmon d hd0, Polynomial.coeff_monomial_same] at hc
      simp [hc]
    · intro e he hed
      rw [hmon e (Finset.mem_filter.mp he).2, Polynomial.coeff_monomial]
      refine if_neg fun h1 => hed ?_
      ext i; fin_cases i
      · exact (Finset.mem_filter.mp he).2.trans hd0.symm
      · exact h1
    · intro hnd; exact absurd hd hnd
  rw [hdecomp, hzero1, zero_add]
  exact hdvd2

lemma xR_pow_dvd_of_mul_yR_pow :
    ∀ (a b : ℕ) (p q : R), yR ^ b * p = xR ^ a * q → xR ^ a ∣ p
  | 0, _, p, _, _ => by simp
  | a + 1, b, p, q, h => by
    let φ : R →+* Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
    have hφ : φ (yR ^ b * p) = 0 := by
      rw [h, pow_succ', mul_assoc, map_mul]
      have : φ xR = 0 := by simp [φ, xR]
      rw [this, zero_mul]
    rw [map_mul, map_pow, show φ yR = Polynomial.X by simp [φ, yR]] at hφ
    have hp0 : φ p = 0 :=
      (mul_eq_zero.mp hφ).resolve_left (pow_ne_zero b Polynomial.X_ne_zero)
    rcases xR_dvd_of_eval_zero p hp0 with ⟨p', rfl⟩
    have h' : yR ^ b * p' = xR ^ a * q := by
      apply mul_left_cancel₀ xR_ne_zero
      calc xR * (yR ^ b * p') = yR ^ b * (xR * p') := by ring
        _ = xR ^ (a + 1) * q := h
        _ = xR * (xR ^ a * q) := by ring
    rcases xR_pow_dvd_of_mul_yR_pow a b p' q h' with ⟨r, rfl⟩
    exact ⟨r, by ring⟩

lemma powers_le_nzd {a : R} (ha : a ≠ 0) : Submonoid.powers a ≤ nonZeroDivisors R := by
  rintro _ ⟨k, rfl⟩
  exact pow_mem (mem_nonZeroDivisors_of_ne_zero ha) k

lemma ιS_injective : Function.Injective ιS := by
  intro r₁ r₂ h
  have h1 : algebraMap R Rx r₁ = algebraMap R Rx r₂ := congrArg Prod.fst h
  exact IsLocalization.injective Rx (powers_le_nzd xR_ne_zero) h1

lemma hartogs_exact (s : S) :
    letI : Algebra R S := ιS.toAlgebra
    (1 : S) ⊗ₜ[R] s = s ⊗ₜ[R] (1 : S) → ∃ r : R, ιS r = s := by
  letI : Algebra R S := ιS.toAlgebra
  intro heq
  let Rxy := Localization.Away (xR * yR)
  have hux : IsUnit (algebraMap R Rxy xR) :=
    IsUnit.of_mul_eq_one (algebraMap R Rxy yR * IsLocalization.Away.invSelf (xR * yR))
      (by rw [← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf])
  have huy : IsUnit (algebraMap R Rxy yR) :=
    IsUnit.of_mul_eq_one (algebraMap R Rxy xR * IsLocalization.Away.invSelf (xR * yR))
      (by rw [← mul_assoc, ← map_mul, mul_comm yR xR, IsLocalization.Away.mul_invSelf])
  let lx : Rx →ₐ[R] Rxy :=
    { IsLocalization.Away.lift xR hux with
      commutes' := IsLocalization.Away.lift_eq xR hux }
  let ly : Ry →ₐ[R] Rxy :=
    { IsLocalization.Away.lift yR huy with
      commutes' := IsLocalization.Away.lift_eq yR huy }
  let p₁ : S →ₐ[R] Rxy := lx.comp
    { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let p₂ : S →ₐ[R] Rxy := ly.comp
    { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let ψ : TensorProduct R S S →+ Rxy :=
    TensorProduct.liftAddHom
      { toFun := fun s₁ =>
          { toFun := fun s₂ => p₁ s₁ * p₂ s₂
            map_zero' := by rw [map_zero, mul_zero]
            map_add' := fun x y => by rw [map_add, mul_add] }
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp [add_mul] }
      fun r s₁ s₂ => by
        have h1 : p₁ (ιS r * s₁) = algebraMap R Rxy r * p₁ s₁ := by
          rw [map_mul]; exact congrArg (· * p₁ s₁) (p₁.commutes r)
        have h2 : p₂ (ιS r * s₂) = algebraMap R Rxy r * p₂ s₂ := by
          rw [map_mul]; exact congrArg (· * p₂ s₂) (p₂.commutes r)
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hs1 : r • s₁ = ιS r * s₁ :=
          Prod.ext (Algebra.smul_def r s₁.1) (Algebra.smul_def r s₁.2)
        have hs2 : r • s₂ = ιS r * s₂ :=
          Prod.ext (Algebra.smul_def r s₂.1) (Algebra.smul_def r s₂.2)
        rw [hs1, hs2, h1, h2]; ring
  have hψ : ly s.2 = lx s.1 := by
    have h := congrArg ψ heq
    have hl : ψ ((1 : S) ⊗ₜ[R] s) = ly s.2 := by
      change p₁ 1 * p₂ s = ly s.2; rw [map_one, one_mul]; rfl
    have hr : ψ (s ⊗ₜ[R] (1 : S)) = lx s.1 := by
      change p₁ s * p₂ 1 = lx s.1; rw [map_one, mul_one]; rfl
    exact hl.symm.trans (h.trans hr)
  obtain ⟨⟨p, ⟨_, a, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers xR) s.1
  obtain ⟨⟨q, ⟨_, b, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers yR) s.2
  dsimp only at hp hq
  have hcross : algebraMap R Rxy (yR ^ b * p) = algebraMap R Rxy (xR ^ a * q) := by
    have hlx : lx s.1 * algebraMap R Rxy (xR ^ a) = algebraMap R Rxy p := by
      calc lx s.1 * algebraMap R Rxy (xR ^ a)
          = lx (s.1 * algebraMap R Rx (xR ^ a)) := by rw [map_mul, lx.commutes]
        _ = lx (algebraMap R Rx p) := by rw [hp]
        _ = algebraMap R Rxy p := lx.commutes p
    have hly : ly s.2 * algebraMap R Rxy (yR ^ b) = algebraMap R Rxy q := by
      calc ly s.2 * algebraMap R Rxy (yR ^ b)
          = ly (s.2 * algebraMap R Ry (yR ^ b)) := by rw [map_mul, ly.commutes]
        _ = ly (algebraMap R Ry q) := by rw [hq]
        _ = algebraMap R Rxy q := ly.commutes q
    rw [map_mul, map_mul, ← hlx, ← hly, hψ]
    ring
  have hxy_ne : xR * yR ≠ 0 := mul_ne_zero xR_ne_zero yR_ne_zero
  have hR : yR ^ b * p = xR ^ a * q :=
    IsLocalization.injective Rxy (powers_le_nzd hxy_ne) hcross
  obtain ⟨r, rfl⟩ := xR_pow_dvd_of_mul_yR_pow a b p q hR
  have hqr : q = yR ^ b * r := by
    apply mul_left_cancel₀ (pow_ne_zero a xR_ne_zero)
    calc xR ^ a * q = yR ^ b * (xR ^ a * r) := hR.symm
      _ = xR ^ a * (yR ^ b * r) := by ring
  refine ⟨r, Prod.ext ?_ ?_⟩
  · have hux' : IsUnit (algebraMap R Rx (xR ^ a)) :=
      IsLocalization.map_units Rx ⟨xR ^ a, Submonoid.pow_mem _ (Submonoid.mem_powers xR) a⟩
    refine hux'.mul_right_cancel ?_
    rw [hp, map_mul, mul_comm]
    rfl
  · have huy' : IsUnit (algebraMap R Ry (yR ^ b)) :=
      IsLocalization.map_units Ry ⟨yR ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers yR) b⟩
    refine huy'.mul_right_cancel ?_
    rw [hq, hqr, map_mul, mul_comm]
    rfl

lemma effectiveMonoCommAlg_of_equalizer {A₀ B₀ : Type} [CommRing A₀] [CommRing B₀]
    [Algebra ℚ A₀] [Algebra ℚ B₀] (φ : A₀ →ₐ[ℚ] B₀) (hinj : Function.Injective φ)
    (hex : ∀ b : B₀,
      letI : Algebra A₀ B₀ := φ.toRingHom.toAlgebra
      (1 : B₀) ⊗ₜ[A₀] b = b ⊗ₜ[A₀] (1 : B₀) → ∃ a : A₀, φ a = b) :
    IsEffectiveMonoCommAlg φ := by
  letI algAB : Algebra A₀ B₀ := φ.toRingHom.toAlgebra
  have hmem : ∀ (c : Limits.Cone (amitsurDiagram φ)) (t : c.pt),
      ∃ a : A₀, φ a = (c.π.app (SimplexCategory.mk 0)).hom t := fun c t => by
    let δ₀ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 :=
      SimplexCategory.Hom.mk ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
    let δ₁ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 :=
      SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    have hw₀ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (c.w δ₀)) t
    have hw₁ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (c.w δ₁)) t
    exact hex ((c.π.app (SimplexCategory.mk 0)).hom t) (hw₀.trans hw₁.symm)
  refine ⟨{
    lift := fun c =>
      let c₀ := (c.π.app (SimplexCategory.mk 0)).hom
      CommAlgCat.ofHom
        { toFun := fun t => Classical.choose (hmem c t)
          map_one' := hinj ((Classical.choose_spec (hmem c 1)).trans
            (c₀.map_one.trans φ.map_one.symm))
          map_mul' := fun t₁ t₂ => hinj ((Classical.choose_spec (hmem c (t₁ * t₂))).trans
            ((c₀.map_mul t₁ t₂).trans ((congrArg₂ (· * ·) (Classical.choose_spec (hmem c t₁)).symm
              (Classical.choose_spec (hmem c t₂)).symm).trans (φ.map_mul _ _).symm)))
          map_zero' := hinj ((Classical.choose_spec (hmem c 0)).trans
            (c₀.map_zero.trans φ.map_zero.symm))
          map_add' := fun t₁ t₂ => hinj ((Classical.choose_spec (hmem c (t₁ + t₂))).trans
            ((c₀.map_add t₁ t₂).trans ((congrArg₂ (· + ·) (Classical.choose_spec (hmem c t₁)).symm
              (Classical.choose_spec (hmem c t₂)).symm).trans (φ.map_add _ _).symm)))
          commutes' := fun q => hinj ((Classical.choose_spec (hmem c (algebraMap ℚ c.pt q))).trans
            (c₀.commutes q)) }
    fac := fun c m => by
      let θ₀ : SimplexCategory.mk 0 ⟶ m :=
        SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro t
      have hw := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (c.w θ₀)) t
      refine Eq.trans ?_ hw
      change algebraMap A₀ (iterTensor A₀ B₀ m.len) (Classical.choose (hmem c t)) =
        iterIn A₀ B₀ (0 : Fin (m.len + 1)) ((c.π.app (SimplexCategory.mk 0)).hom t)
      have hsp : φ (Classical.choose (hmem c t)) = (c.π.app (SimplexCategory.mk 0)).hom t :=
        Classical.choose_spec (hmem c t)
      exact ((iterIn A₀ B₀ (0 : Fin (m.len + 1))).commutes _).symm.trans
        (congrArg (iterIn A₀ B₀ (0 : Fin (m.len + 1))) hsp)
    uniq := fun c ψ hψ => by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro t
      apply hinj
      have h1 : φ (ψ.hom t) = (c.π.app (SimplexCategory.mk 0)).hom t :=
        AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (hψ (SimplexCategory.mk 0))) t
      exact h1.trans (Classical.choose_spec (hmem c t)).symm }⟩

lemma pi0_equalizer_fEx (b : pi0 BEx) :
    letI : Algebra (pi0 AEx) (pi0 BEx) := (pi0Map fEx).toRingHom.toAlgebra
    (1 : pi0 BEx) ⊗ₜ[pi0 AEx] b = b ⊗ₜ[pi0 AEx] (1 : pi0 BEx) →
      ∃ a : pi0 AEx, pi0Map fEx a = b := by
  letI : Algebra (pi0 AEx) (pi0 BEx) := (pi0Map fEx).toRingHom.toAlgebra
  letI : Algebra R S := ιS.toAlgebra
  let bi : pi0 BEx →+ pi0 BEx →+ TensorProduct R S S :=
    { toFun := fun b₁ =>
        { toFun := fun b₂ => (pi0BExEquiv.symm b₁) ⊗ₜ[R] (pi0BExEquiv.symm b₂)
          map_zero' := by simp only [map_zero, TensorProduct.tmul_zero]
          map_add' := fun x y => by simp only [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun _ => by simp [TensorProduct.zero_tmul]
      map_add' := fun x y => AddMonoidHom.ext fun _ => by simp [TensorProduct.add_tmul] }
  have hmid : ∀ (z : pi0 AEx) (b₁ b₂ : pi0 BEx),
      bi (z • b₁) b₂ = bi b₁ (z • b₂) := by
    intro z b₁ b₂
    obtain ⟨r, rfl⟩ := pi0AExEquiv.surjective z
    obtain ⟨s₁, rfl⟩ := pi0BExEquiv.surjective b₁
    obtain ⟨s₂, rfl⟩ := pi0BExEquiv.surjective b₂
    have hl : pi0BExEquiv.symm (pi0AExEquiv r • pi0BExEquiv s₁) = r • s₁ := by
      have hs1 : r • s₁ = ιS r * s₁ := Prod.ext (Algebra.smul_def r s₁.1) (Algebra.smul_def r s₁.2)
      rw [hs1]
      change pi0BExEquiv.symm (pi0Map fEx (pi0AExEquiv r) * pi0BExEquiv s₁) = ιS r * s₁
      rw [pi0Map_fEx_apply, ← map_mul, pi0BExEquiv.symm_apply_apply]
    have hr : pi0BExEquiv.symm (pi0AExEquiv r • pi0BExEquiv s₂) = r • s₂ := by
      have hs2 : r • s₂ = ιS r * s₂ := Prod.ext (Algebra.smul_def r s₂.1) (Algebra.smul_def r s₂.2)
      rw [hs2]
      change pi0BExEquiv.symm (pi0Map fEx (pi0AExEquiv r) * pi0BExEquiv s₂) = ιS r * s₂
      rw [pi0Map_fEx_apply, ← map_mul, pi0BExEquiv.symm_apply_apply]
    dsimp only [bi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hl, hr, pi0BExEquiv.symm_apply_apply, pi0BExEquiv.symm_apply_apply]
    exact TensorProduct.smul_tmul r s₁ s₂
  let lmap : TensorProduct (pi0 AEx) (pi0 BEx) (pi0 BEx) →+ TensorProduct R S S :=
    TensorProduct.liftAddHom bi hmid
  intro hb
  obtain ⟨s, rfl⟩ := pi0BExEquiv.surjective b
  have heqS : (1 : S) ⊗ₜ[R] s = s ⊗ₜ[R] (1 : S) := by
    have h := congrArg lmap hb
    simp only [lmap, TensorProduct.liftAddHom_tmul, bi, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      map_one, pi0BExEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨r, hr⟩ := hartogs_exact s heqS
  exact ⟨pi0AExEquiv r, by rw [pi0Map_fEx_apply, hr]⟩

lemma isEffectiveMonoCommAlg_pi0_fEx : IsEffectiveMonoCommAlg (pi0Map fEx) := by
  refine effectiveMonoCommAlg_of_equalizer (pi0Map fEx) (fun z₁ z₂ h => ?_) pi0_equalizer_fEx
  obtain ⟨r₁, rfl⟩ := pi0AExEquiv.surjective z₁
  obtain ⟨r₂, rfl⟩ := pi0AExEquiv.surjective z₂
  rw [pi0Map_fEx_apply, pi0Map_fEx_apply] at h
  exact congrArg pi0AExEquiv (ιS_injective (pi0BExEquiv.injective h))

/-! ### Section 5: `ℤ`-graded chain complexes, mapping cones, and polynomial localization -/

structure RChain where
  V : ℤ → Type
  [grp : ∀ n, AddCommGroup (V n)]
  [mod : ∀ n, Module ℚ (V n)]
  d : ∀ n : ℤ, V n →ₗ[ℚ] V (n - 1)
  d_sq : ∀ (n : ℤ) (x : V n), d (n - 1) (d n x) = 0
  act : ∀ n : ℤ, R →+* Module.End ℚ (V n)
  d_act : ∀ (n : ℤ) (r : R) (x : V n), d n (act n r x) = act (n - 1) r (d n x)

instance (C : RChain) (n : ℤ) : AddCommGroup (C.V n) := C.grp n
instance (C : RChain) (n : ℤ) : Module ℚ (C.V n) := C.mod n

def RChain.bdry (C : RChain) (n : ℤ) : C.V (n + 1) →ₗ[ℚ] C.V n :=
  (degCast ℚ C.V (add_sub_cancel_right n 1)).comp (C.d (n + 1))

lemma RChain.d_bdry (C : RChain) (n : ℤ) (x : C.V (n + 1)) : C.d n (C.bdry n x) = 0 := by
  have hd : ∀ {a b : ℤ} (h : a = b) (u : C.V a),
      C.d b (degCast ℚ C.V h u) = degCast ℚ C.V (congrArg (· - 1) h) (C.d a u) := by
    intro a b h u; cases h; rfl
  change C.d n (degCast ℚ C.V (add_sub_cancel_right n 1) (C.d (n + 1) x)) = 0
  rw [hd, C.d_sq, map_zero]

lemma RChain.act_degCast (C : RChain) {a b : ℤ} (h : a = b) (r : R) (x : C.V a) :
    C.act b r (degCast ℚ C.V h x) = degCast ℚ C.V h (C.act a r x) := by
  cases h; rfl

lemma RChain.bdry_act (C : RChain) (n : ℤ) (r : R) (x : C.V (n + 1)) :
    C.bdry n (C.act (n + 1) r x) = C.act n r (C.bdry n x) := by
  change degCast ℚ C.V _ (C.d (n + 1) (C.act (n + 1) r x)) = _
  rw [C.d_act, ← C.act_degCast]; rfl

def RChain.IsExact (C : RChain) : Prop :=
  ∀ (n : ℤ) (x : C.V n), C.d n x = 0 → ∃ y : C.V (n + 1), C.bdry n y = x

def RChain.PosExact (C : RChain) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ x : C.V n, C.d n x = 0 → ∃ y : C.V (n + 1), C.bdry n y = x

noncomputable def RChain.bdrySub (C : RChain) (n : ℤ) : Submodule ℚ (LinearMap.ker (C.d n)) :=
  (LinearMap.range (C.bdry n)).comap (LinearMap.ker (C.d n)).subtype

def RChain.H (C : RChain) (n : ℤ) : Type :=
  LinearMap.ker (C.d n) ⧸ C.bdrySub n

noncomputable instance (C : RChain) (n : ℤ) : AddCommGroup (C.H n) :=
  Submodule.Quotient.addCommGroup (C.bdrySub n)

noncomputable instance (C : RChain) (n : ℤ) : Module ℚ (C.H n) :=
  Submodule.Quotient.module (C.bdrySub n)

noncomputable def RChain.actH (C : RChain) (n : ℤ) : R →+* Module.End ℚ (C.H n) where
  toFun r :=
    Submodule.mapQ (C.bdrySub n) (C.bdrySub n)
      ((C.act n r).restrict fun x hx =>
        LinearMap.mem_ker.mpr ((C.d_act n r x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero])))
      fun _ hx => by
        rcases hx with ⟨w, hw⟩
        exact ⟨C.act (n + 1) r w, (C.bdry_act n r w).trans (congrArg (C.act n r) hw)⟩
  map_one' := LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
    apply congrArg (Submodule.Quotient.mk (p := C.bdrySub n)); ext
    change (C.act n 1) x.1 = x.1; rw [map_one]; rfl
  map_mul' r s := LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
    apply congrArg (Submodule.Quotient.mk (p := C.bdrySub n)); ext
    change (C.act n (r * s)) x.1 = C.act n r (C.act n s x.1)
    rw [map_mul]; rfl
  map_zero' := LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
    apply congrArg (Submodule.Quotient.mk (p := C.bdrySub n)); ext
    change (C.act n 0) x.1 = 0; rw [map_zero]; rfl
  map_add' r s := LinearMap.ext fun q => Quotient.inductionOn' q fun x => by
    apply congrArg (Submodule.Quotient.mk (p := C.bdrySub n)); ext
    change (C.act n (r + s)) x.1 = C.act n r x.1 + C.act n s x.1
    rw [map_add]; rfl

noncomputable instance instRChainHModR (C : RChain) (n : ℤ) : Module R (C.H n) :=
  Module.compHom (C.H n) (C.actH n)

structure RChainMap (C₁ C₂ : RChain) where
  f : ∀ n : ℤ, C₁.V n →ₗ[ℚ] C₂.V n
  map_d : ∀ (n : ℤ) (x : C₁.V n), f (n - 1) (C₁.d n x) = C₂.d n (f n x)
  map_act : ∀ (n : ℤ) (r : R) (x : C₁.V n), f n (C₁.act n r x) = C₂.act n r (f n x)

lemma RChainMap.map_bdry {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) (n : ℤ) (x : C₁.V (n + 1)) :
    φ.f n (C₁.bdry n x) = C₂.bdry n (φ.f (n + 1) x) := by
  change φ.f n (degCast ℚ C₁.V _ (C₁.d (n + 1) x)) = _
  rw [degCast_nat φ.f, φ.map_d]; rfl

noncomputable def RChainMap.mapH {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) (n : ℤ) :
    C₁.H n →ₗ[R] C₂.H n :=
  let qmap : C₁.H n →ₗ[ℚ] C₂.H n :=
    Submodule.mapQ (C₁.bdrySub n) (C₂.bdrySub n)
      ((φ.f n).restrict fun x hx =>
        LinearMap.mem_ker.mpr
          ((φ.map_d n x).symm.trans (by rw [LinearMap.mem_ker.mp hx, map_zero])))
      fun _ hx => by
        rcases hx with ⟨w, hw⟩
        exact ⟨φ.f (n + 1) w, (φ.map_bdry n w).symm.trans (congrArg (φ.f n) hw)⟩
  { toFun := qmap
    map_add' := qmap.map_add
    map_smul' := fun r q => Quotient.inductionOn' q fun x =>
      congrArg (Submodule.Quotient.mk (p := C₂.bdrySub n))
        (Subtype.ext (φ.map_act n r x.1)) }

def RChainMap.IsQIso {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) : Prop :=
  ∀ n : ℤ, Function.Bijective (φ.mapH n)

def RChainMap.ofEquiv {C₁ C₂ : RChain} (e : ∀ n : ℤ, C₁.V n ≃ₗ[ℚ] C₂.V n)
    (hd : ∀ (n : ℤ) (x : C₁.V n), e (n - 1) (C₁.d n x) = C₂.d n (e n x))
    (ha : ∀ (n : ℤ) (r : R) (x : C₁.V n), e n (C₁.act n r x) = C₂.act n r (e n x)) :
    RChainMap C₁ C₂ where
  f n := (e n).toLinearMap
  map_d := hd
  map_act := ha

def RChainMap.symmOfEquiv {C₁ C₂ : RChain} (e : ∀ n : ℤ, C₁.V n ≃ₗ[ℚ] C₂.V n)
    (hd : ∀ (n : ℤ) (x : C₁.V n), e (n - 1) (C₁.d n x) = C₂.d n (e n x))
    (ha : ∀ (n : ℤ) (r : R) (x : C₁.V n), e n (C₁.act n r x) = C₂.act n r (e n x)) :
    RChainMap C₂ C₁ where
  f n := (e n).symm.toLinearMap
  map_d n y := (e (n - 1)).injective (by simp [hd])
  map_act n r y := (e n).injective (by simp [ha])

lemma RChainMap.isQIso_ofEquiv {C₁ C₂ : RChain} (e : ∀ n : ℤ, C₁.V n ≃ₗ[ℚ] C₂.V n)
    (hd : ∀ (n : ℤ) (x : C₁.V n), e (n - 1) (C₁.d n x) = C₂.d n (e n x))
    (ha : ∀ (n : ℤ) (r : R) (x : C₁.V n), e n (C₁.act n r x) = C₂.act n r (e n x)) :
    (RChainMap.ofEquiv e hd ha).IsQIso := by
  let ψ := RChainMap.symmOfEquiv e hd ha
  intro n
  refine Function.bijective_iff_has_inverse.mpr ⟨ψ.mapH n, fun q => ?_, fun q => ?_⟩
  · refine Quotient.inductionOn' q fun x => ?_
    exact congrArg (Submodule.Quotient.mk (p := C₁.bdrySub n))
      (Subtype.ext ((e n).symm_apply_apply x.1))
  · refine Quotient.inductionOn' q fun y => ?_
    exact congrArg (Submodule.Quotient.mk (p := C₂.bdrySub n))
      (Subtype.ext ((e n).apply_symm_apply y.1))

lemma RChain.posExact_iff {C₁ C₂ : RChain} {φ : RChainMap C₁ C₂} (hφ : φ.IsQIso) :
    C₁.PosExact ↔ C₂.PosExact := by
  have hzero : ∀ (C : RChain) (n : ℤ),
      (∀ x : C.V n, C.d n x = 0 → ∃ y : C.V (n + 1), C.bdry n y = x) ↔
        ∀ q : C.H n, q = 0 := by
    intro C n
    constructor
    · intro h q
      refine Quotient.inductionOn' q fun x => ?_
      exact (Submodule.Quotient.mk_eq_zero (C.bdrySub n)).mpr (h x.1 x.2)
    · intro h x hx
      exact (Submodule.Quotient.mk_eq_zero (C.bdrySub n)).mp
        (h (Submodule.Quotient.mk ⟨x, hx⟩))
  constructor
  · intro h1 n hn
    rw [hzero]
    intro q
    obtain ⟨q₀, rfl⟩ := (hφ n).2 q
    rw [(hzero C₁ n).mp (h1 n hn) q₀, map_zero]
  · intro h2 n hn
    rw [hzero]
    intro q
    exact (hφ n).1 (by rw [map_zero]; exact (hzero C₂ n).mp (h2 n hn) _)

noncomputable def RChainMap.equivH0 {C₁ C₂ : RChain} {φ : RChainMap C₁ C₂} (hφ : φ.IsQIso) :
    C₁.H 0 ≃ₗ[R] C₂.H 0 :=
  LinearEquiv.ofBijective (φ.mapH 0) (hφ 0)

noncomputable abbrev mappingCone {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) : RChain where
  V n := C₁.V (n - 1) × C₂.V n
  d n :=
    { toFun := fun p => (-C₁.d (n - 1) p.1, φ.f (n - 1) p.1 + C₂.d n p.2)
      map_add' := fun p q => Prod.ext (by simp [add_comm]) (by simp; abel)
      map_smul' := fun c p => by ext <;> simp [smul_add] }
  d_sq n p := by
    ext
    · simp [C₁.d_sq]
    · simp [φ.map_d, C₂.d_sq]
  act n :=
    { toFun := fun r => (C₁.act (n - 1) r).prodMap (C₂.act n r)
      map_one' := by ext p <;> simp
      map_mul' := fun r s => by ext p <;> simp
      map_zero' := by ext p <;> simp
      map_add' := fun r s => by ext p <;> simp }
  d_act n r p := by
    ext
    · simp [C₁.d_act]
    · simp [φ.map_act, C₂.d_act]

lemma mappingCone_bdry {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) (n : ℤ)
    (w : C₁.V (n + 1 - 1) × C₂.V (n + 1)) :
    (mappingCone φ).bdry n w =
      (-C₁.bdry (n - 1) (degCast ℚ C₁.V (by omega) w.1),
        φ.f n (degCast ℚ C₁.V (add_sub_cancel_right n 1) w.1) + C₂.bdry n w.2) := by
  let h : n + 1 - 1 = n := add_sub_cancel_right n 1
  change degCast ℚ (mappingCone φ).V h
    (-C₁.d (n + 1 - 1) w.1, φ.f (n + 1 - 1) w.1 + C₂.d (n + 1) w.2) = _
  have hpair : ∀ {a b : ℤ} (hab : a = b) (u : C₁.V (a - 1)) (v : C₂.V a),
      degCast ℚ (mappingCone φ).V hab (u, v) =
        (degCast ℚ C₁.V (congrArg (· - 1) hab) u, degCast ℚ C₂.V hab v) := by
    intro a b hab u v; cases hab; rfl
  rw [hpair, map_neg, map_add, ← degCast_nat φ.f h]
  congr 2
  change degCast ℚ C₁.V (congrArg (· - 1) h) (C₁.d (n + 1 - 1) w.1) =
    degCast ℚ C₁.V (add_sub_cancel_right (n - 1) 1)
      (C₁.d (n - 1 + 1) (degCast ℚ C₁.V _ w.1))
  have hd : ∀ {a b : ℤ} (hab : a = b) (u : C₁.V a),
      C₁.d b (degCast ℚ C₁.V hab u) = degCast ℚ C₁.V (congrArg (· - 1) hab) (C₁.d a u) := by
    intro a b hab u; cases hab; rfl
  rw [hd, degCast_trans]

lemma isExact_mappingCone_iff {C₁ C₂ : RChain} (φ : RChainMap C₁ C₂) :
    (mappingCone φ).IsExact ↔ φ.IsQIso := by
  constructor
  · intro hex n
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      rw [← sub_eq_zero] at hq ⊢
      obtain ⟨x, hx⟩ : ∃ x : LinearMap.ker (C₁.d n),
          Submodule.Quotient.mk (p := C₁.bdrySub n) x = q₁ - q₂ :=
        Quotient.inductionOn' (q₁ - q₂) fun x => ⟨x, rfl⟩
      rw [← map_sub] at hq
      rw [← hx] at hq ⊢
      rcases (Submodule.Quotient.mk_eq_zero _).mp hq with ⟨y, hy⟩
      change C₂.bdry n y = φ.f n x.1 at hy
      have hcyc : (mappingCone φ).d (n + 1)
          (degCast ℚ C₁.V (add_sub_cancel_right n 1).symm x.1, -y) = 0 := by
        have hd : ∀ {a b : ℤ} (hab : a = b) (u : C₁.V a),
            C₁.d b (degCast ℚ C₁.V hab u) = degCast ℚ C₁.V (congrArg (· - 1) hab) (C₁.d a u) := by
          intro a b hab u; cases hab; rfl
        ext
        · change -C₁.d (n + 1 - 1) (degCast ℚ C₁.V _ x.1) = 0
          rw [hd, LinearMap.mem_ker.mp x.2, map_zero, neg_zero]
        · change φ.f (n + 1 - 1) (degCast ℚ C₁.V _ x.1) + C₂.d (n + 1) (-y) = 0
          rw [degCast_nat φ.f, map_neg]
          apply degCast_injective C₂.V (add_sub_cancel_right n 1)
          rw [map_add, map_zero, degCast_trans, degCast_rfl, map_neg]
          change φ.f n x.1 + -C₂.bdry n y = 0
          rw [hy, add_neg_cancel]
      rcases hex (n + 1) _ hcyc with ⟨w, hw⟩
      rw [mappingCone_bdry] at hw
      have hw1 := congrArg Prod.fst hw
      dsimp only at hw1
      refine (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨-degCast ℚ C₁.V (by omega) w.1, ?_⟩
      apply degCast_injective C₁.V (add_sub_cancel_right n 1).symm
      rw [map_neg]
      have hb : ∀ {a b : ℤ} (hab : a = b) (u : C₁.V (a + 1)),
          degCast ℚ C₁.V hab (C₁.bdry a u) =
            C₁.bdry b (degCast ℚ C₁.V (congrArg (· + 1) hab) u) := by
        intro a b hab u; cases hab; rfl
      rw [map_neg, hb, degCast_trans]
      exact hw1
    · intro q
      refine Quotient.inductionOn' q fun y => ?_
      have hcyc : (mappingCone φ).d n (0, y.1) = 0 := by
        ext
        · simp
        · change φ.f (n - 1) 0 + C₂.d n y.1 = 0
          rw [map_zero, zero_add, LinearMap.mem_ker.mp y.2]
      rcases hex n (0, y.1) hcyc with ⟨w, hw⟩
      rw [mappingCone_bdry] at hw
      have hw1 : C₁.bdry (n - 1) (degCast ℚ C₁.V (by omega) w.1) = 0 :=
        neg_eq_zero.mp (congrArg Prod.fst hw)
      let x : C₁.V n := degCast ℚ C₁.V (add_sub_cancel_right n 1) w.1
      have hx : C₁.d n x = 0 := by
        have hd : ∀ {a b : ℤ} (hab : a = b) (u : C₁.V a),
            C₁.d b (degCast ℚ C₁.V hab u) = degCast ℚ C₁.V (congrArg (· - 1) hab) (C₁.d a u) := by
          intro a b hab u; cases hab; rfl
        change degCast ℚ C₁.V _ (C₁.d (n - 1 + 1) (degCast ℚ C₁.V _ w.1)) = 0 at hw1
        rw [hd, degCast_trans] at hw1
        have hw1' : C₁.d (n + 1 - 1) w.1 = 0 :=
          degCast_injective C₁.V _ (hw1.trans (map_zero _).symm)
        dsimp only [x]
        rw [hd, hw1', map_zero]
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      symm
      refine (Submodule.Quotient.eq _).mpr ⟨w.2, ?_⟩
      have hw2 : φ.f n x + C₂.bdry n w.2 = y.1 := congrArg Prod.snd hw
      exact eq_sub_of_add_eq' hw2
  · intro hq n p hp
    have hp1 : C₁.d (n - 1) p.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst hp)
    have hp2 : φ.f (n - 1) p.1 + C₂.d n p.2 = 0 := congrArg Prod.snd hp
    have hq0 : φ.mapH (n - 1) (Submodule.Quotient.mk ⟨p.1, hp1⟩) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨-degCast ℚ C₂.V (sub_add_cancel n 1).symm p.2, ?_⟩
      have hd : ∀ {a b : ℤ} (hab : a = b) (u : C₂.V a),
          C₂.d b (degCast ℚ C₂.V hab u) = degCast ℚ C₂.V (congrArg (· - 1) hab) (C₂.d a u) := by
        intro a b hab u; cases hab; rfl
      rw [map_neg]
      change -degCast ℚ C₂.V _ (C₂.d (n - 1 + 1) (degCast ℚ C₂.V _ p.2)) = φ.f (n - 1) p.1
      rw [hd, degCast_trans, degCast_rfl]
      exact neg_eq_iff_add_eq_zero.mpr ((add_comm (C₂.d n p.2) (φ.f (n - 1) p.1)).trans hp2)
    have hp1_b :=
      (Submodule.Quotient.mk_eq_zero _).mp ((hq (n - 1)).1 (hq0.trans (map_zero _).symm))
    rcases hp1_b with ⟨u, hu⟩
    let u' : C₁.V n := degCast ℚ C₁.V (sub_add_cancel n 1) u
    have hdu' : C₁.bdry (n - 1) (degCast ℚ C₁.V (sub_add_cancel n 1).symm u') = p.1 := by
      simpa [u'] using hu
    have hcyc2 : C₂.d n (p.2 + φ.f n u') = 0 := by
      rw [map_add, ← φ.map_d]
      have hfu : φ.f (n - 1) (C₁.d n u') = φ.f (n - 1) p.1 := by
        congr 1
        have hup : C₁.bdry (n - 1) u = p.1 := hu
        rw [← hup]
        change C₁.d n (degCast ℚ C₁.V (sub_add_cancel n 1) u) =
          degCast ℚ C₁.V (add_sub_cancel_right (n - 1) 1) (C₁.d (n - 1 + 1) u)
        have hd : ∀ {a b : ℤ} (hab : a = b) (v : C₁.V a),
            C₁.d b (degCast ℚ C₁.V hab v) = degCast ℚ C₁.V (congrArg (· - 1) hab) (C₁.d a v) := by
          intro a b hab v; cases hab; rfl
        rw [hd]
      rw [hfu, add_comm, hp2]
    obtain ⟨q₀, hq₀⟩ := (hq n).2 (Submodule.Quotient.mk ⟨p.2 + φ.f n u', hcyc2⟩)
    obtain ⟨z, rfl⟩ : ∃ z : LinearMap.ker (C₁.d n), Submodule.Quotient.mk z = q₀ :=
      Quotient.inductionOn' q₀ fun z => ⟨z, rfl⟩
    rcases (Submodule.Quotient.eq _).mp hq₀.symm with ⟨v, hv⟩
    have hv' : C₂.bdry n v = p.2 + φ.f n u' - φ.f n z.1 := hv
    refine ⟨(degCast ℚ C₁.V (add_sub_cancel_right n 1).symm (z.1 - u'), v), ?_⟩
    rw [mappingCone_bdry]
    ext
    · dsimp only
      rw [degCast_trans, map_sub]
      have hdz : C₁.bdry (n - 1) (degCast ℚ C₁.V (sub_add_cancel n 1).symm z.1) = 0 := by
        have hd : ∀ {a b : ℤ} (hab : a = b) (w : C₁.V a),
            C₁.d b (degCast ℚ C₁.V hab w) = degCast ℚ C₁.V (congrArg (· - 1) hab) (C₁.d a w) := by
          intro a b hab w; cases hab; rfl
        change degCast ℚ C₁.V _ (C₁.d (n - 1 + 1) (degCast ℚ C₁.V _ z.1)) = 0
        rw [hd, LinearMap.mem_ker.mp z.2, map_zero, map_zero]
      rw [map_sub, hdz, hdu', zero_sub, neg_neg]
    · dsimp only
      rw [degCast_trans, degCast_rfl, map_sub, hv']
      abel

lemma coneMap_isQIso {C₁ C₂ : RChain} (u₁ : RChainMap C₁ C₁) (u₂ : RChainMap C₂ C₂)
    (α : RChainMap C₁ C₂) (hcomm : ∀ (n : ℤ) (x : C₁.V n), α.f n (u₁.f n x) = u₂.f n (α.f n x))
    (hα : α.IsQIso) :
    (RChainMap.mk
      (fun n => (α.f (n - 1)).prodMap (α.f n))
      (fun n p => by ext <;> simp [α.map_d, hcomm])
      (fun n r p => by ext <;> simp [α.map_act]) :
        RChainMap (mappingCone u₁) (mappingCone u₂)).IsQIso := by
  let β : RChainMap (mappingCone u₁) (mappingCone u₂) :=
    ⟨fun n => (α.f (n - 1)).prodMap (α.f n),
      fun n p => by ext <;> simp [α.map_d, hcomm],
      fun n r p => by ext <;> simp [α.map_act]⟩
  rw [← isExact_mappingCone_iff]
  have hex : (mappingCone α).IsExact := (isExact_mappingCone_iff α).mpr hα
  let U : ∀ n : ℤ, (mappingCone α).V n →ₗ[ℚ] (mappingCone α).V n :=
    fun n => (u₁.f (n - 1)).prodMap (u₂.f n)
  have hUd : ∀ (n : ℤ) (x : (mappingCone α).V n),
      U (n - 1) ((mappingCone α).d n x) = (mappingCone α).d n (U n x) := by
    intro n x; ext <;> simp [U, mappingCone, u₁.map_d, u₂.map_d, hcomm]
  have hUb : ∀ (n : ℤ) (w : (mappingCone α).V (n + 1)),
      U n ((mappingCone α).bdry n w) = (mappingCone α).bdry n (U (n + 1) w) := by
    intro n w
    change U n (degCast ℚ (mappingCone α).V _ ((mappingCone α).d (n + 1) w)) = _
    rw [degCast_nat U, hUd]; rfl
  intro n z hz
  rcases z with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  have h1 : (mappingCone α).d (n - 1) (x₁, -y₁) = 0 := by
    refine Prod.ext (neg_eq_zero.mp (congrArg (fun t => t.1.1) hz)) ?_
    have h21 : α.f (n - 1 - 1) x₁ + -C₂.d (n - 1) y₁ = 0 := congrArg (fun t => t.2.1) hz
    change α.f (n - 1 - 1) x₁ + C₂.d (n - 1) (-y₁) = 0
    rwa [map_neg]
  rcases hex (n - 1) (x₁, -y₁) h1 with ⟨w₁, hw₁⟩
  let w₁' : (mappingCone α).V n := degCast ℚ (mappingCone α).V (sub_add_cancel n 1) w₁
  have hdw₁' : (mappingCone α).d n w₁' = (x₁, -y₁) := by
    rw [← hw₁]
    have hd : ∀ {a b : ℤ} (hab : a = b) (v : (mappingCone α).V a),
        (mappingCone α).d b (degCast ℚ (mappingCone α).V hab v) =
          degCast ℚ (mappingCone α).V (congrArg (· - 1) hab) ((mappingCone α).d a v) := by
      intro a b hab v; cases hab; rfl
    exact hd _ w₁
  have h2 : (mappingCone α).d n ((x₂, y₂) - U n w₁') = 0 := by
    rw [map_sub, ← hUd, hdw₁']
    refine Prod.ext ?_ ?_
    · have h12 : -(u₁.f (n - 1 - 1) x₁ + C₁.d (n - 1) x₂) = 0 := congrArg (fun t => t.1.2) hz
      change -C₁.d (n - 1) x₂ - u₁.f (n - 1 - 1) x₁ = 0
      rw [← h12]; abel
    · have h22 : α.f (n - 1) x₂ + (u₂.f (n - 1) y₁ + C₂.d n y₂) = 0 := congrArg (fun t => t.2.2) hz
      change (α.f (n - 1) x₂ + C₂.d n y₂) - u₂.f (n - 1) (-y₁) = 0
      rw [map_neg, sub_neg_eq_add, ← h22]; abel
  rcases hex n ((x₂, y₂) - U n w₁') h2 with ⟨w₂, hw₂⟩
  have hbd1 : (mappingCone α).bdry (n - 1)
      (degCast ℚ (mappingCone α).V (sub_add_cancel n 1).symm w₁') = (x₁, -y₁) := by
    have : degCast ℚ (mappingCone α).V (sub_add_cancel n 1).symm w₁' = w₁ := by
      dsimp only [w₁']; rw [degCast_trans, degCast_rfl]
    rw [this]; exact hw₁
  rw [mappingCone_bdry] at hbd1 hw₂
  have hpair1 : ∀ {a b : ℤ} (hab : a = b) (p : (mappingCone α).V a),
      (degCast ℚ (mappingCone α).V hab p).1 = degCast ℚ C₁.V (congrArg (· - 1) hab) p.1 := by
    intro a b hab p; cases hab; rfl
  have hpair2 : ∀ {a b : ℤ} (hab : a = b) (p : (mappingCone α).V a),
      (degCast ℚ (mappingCone α).V hab p).2 = degCast ℚ C₂.V hab p.2 := by
    intro a b hab p; cases hab; rfl
  have ha1 : C₁.bdry (n - 1 - 1) (degCast ℚ C₁.V (by omega) w₁'.1) = -x₁ := by
    have hfst := congrArg Prod.fst hbd1
    dsimp only at hfst; rw [hpair1, degCast_trans] at hfst
    exact neg_eq_iff_eq_neg.mp hfst
  have ha2 : α.f (n - 1) w₁'.1 +
      C₂.bdry (n - 1) (degCast ℚ C₂.V (sub_add_cancel n 1).symm w₁'.2) = -y₁ := by
    have hsnd := congrArg Prod.snd hbd1
    dsimp only at hsnd; rwa [hpair1, degCast_trans, degCast_rfl, hpair2] at hsnd
  have hb1 : -C₁.bdry (n - 1) (degCast ℚ C₁.V (by omega) w₂.1) = x₂ - u₁.f (n - 1) w₁'.1 :=
    congrArg Prod.fst hw₂
  have hb2 : α.f n (degCast ℚ C₁.V (add_sub_cancel_right n 1) w₂.1) + C₂.bdry n w₂.2 =
      y₂ - u₂.f n w₁'.2 :=
    congrArg Prod.snd hw₂
  let u₁w : C₁.V (n + 1 - 1 - 1) := degCast ℚ C₁.V (by omega) (-w₁'.1)
  let u₂w : C₁.V (n + 1 - 1) := degCast ℚ C₁.V (by omega) w₂.1
  let v₁w : C₂.V (n + 1 - 1) := degCast ℚ C₂.V (by omega) w₁'.2
  let v₂w : C₂.V (n + 1) := w₂.2
  refine ⟨((u₁w, u₂w), (v₁w, v₂w)), ?_⟩
  rw [mappingCone_bdry]
  have hbm1 := mappingCone_bdry u₁ (n - 1)
  have hbm2 := mappingCone_bdry u₂ n
  have hp1 : ∀ (C : RChain) (u : RChainMap C C) {a b : ℤ} (hab : a = b) (p : (mappingCone u).V a),
      degCast ℚ (mappingCone u).V hab p =
        (degCast ℚ C.V (congrArg (· - 1) hab) p.1, degCast ℚ C.V hab p.2) := by
    intro C u a b hab p; cases hab; rfl
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change -((mappingCone u₁).bdry (n - 1) _).1 = x₁
    rw [hbm1, hp1]; dsimp only [u₁w]
    simp only [map_neg, degCast_trans, ha1, neg_neg]
  · change -((mappingCone u₁).bdry (n - 1) _).2 = x₂
    rw [hbm1, hp1]; dsimp only [u₁w, u₂w]
    simp only [map_neg, degCast_trans, degCast_rfl]
    rw [neg_add_rev, neg_neg, add_comm, hb1]; abel
  · change (β.f n (degCast ℚ (mappingCone u₁).V _ (u₁w, u₂w))).1 +
      ((mappingCone u₂).bdry n (v₁w, v₂w)).1 = y₁
    rw [hbm2, hp1]; dsimp only [β, u₁w, v₁w, LinearMap.prodMap_apply]
    simp only [map_neg, degCast_trans, degCast_rfl]
    rw [← neg_eq_iff_eq_neg.mpr ha2]; abel
  · change (β.f n (degCast ℚ (mappingCone u₁).V _ (u₁w, u₂w))).2 +
      ((mappingCone u₂).bdry n (v₁w, v₂w)).2 = y₂
    rw [hbm2, hp1]; dsimp only [β, u₂w, v₁w, v₂w, LinearMap.prodMap_apply]
    simp only [degCast_trans, degCast_rfl]
    rw [eq_add_of_sub_eq hb2.symm]; abel

noncomputable abbrev piRChain {ι : Type} (F : ι → RChain) : RChain where
  V n := ∀ i, (F i).V n
  d n :=
    { toFun := fun x i => (F i).d n (x i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  d_sq n x := funext fun i => (F i).d_sq n (x i)
  act n :=
    { toFun := fun r =>
        { toFun := fun x i => (F i).act n r (x i)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
      map_one' := by ext x i; change (F i).act n 1 (x i) = x i; rw [map_one]; rfl
      map_mul' := fun r s => by
        ext x i; change (F i).act n (r * s) (x i) = _; rw [map_mul]; rfl
      map_zero' := by ext x i; change (F i).act n 0 (x i) = 0; rw [map_zero]; rfl
      map_add' := fun r s => by
        ext x i; change (F i).act n (r + s) (x i) = _; rw [map_add]; rfl }
  d_act n r x := funext fun i => (F i).d_act n r (x i)

lemma piRChain_posExact {ι : Type} {F : ι → RChain} (h : ∀ i, (F i).PosExact) :
    (piRChain F).PosExact := by
  have hpi : ∀ {a b : ℤ} (hab : a = b) (u : ∀ i, (F i).V a) (i : ι),
      (degCast ℚ (piRChain F).V hab u : ∀ i, (F i).V b) i = degCast ℚ (F i).V hab (u i) := by
    intro a b hab u i; cases hab; rfl
  intro n hn (x : ∀ i, (F i).V n) hx
  have hi : ∀ i, ∃ y : (F i).V (n + 1), (F i).bdry n y = x i :=
    fun i => h i n hn (x i) (congrFun hx i)
  exact ⟨fun i => Classical.choose (hi i),
    funext fun i => (hpi _ _ i).trans (Classical.choose_spec (hi i))⟩

noncomputable def piRChain_H0Equiv {ι : Type} (F : ι → RChain) :
    (piRChain F).H 0 ≃ₗ[R] ∀ i, (F i).H 0 := by
  have hpi : ∀ {a b : ℤ} (hab : a = b) (u : ∀ i, (F i).V a) (i : ι),
      (degCast ℚ (piRChain F).V hab u : ∀ i, (F i).V b) i = degCast ℚ (F i).V hab (u i) := by
    intro a b hab u i; cases hab; rfl
  let prL : ∀ i : ι, (piRChain F).V 0 →ₗ[ℚ] (F i).V 0 := fun i =>
    { toFun := fun x => (x : ∀ j, (F j).V 0) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projH : ∀ i : ι, (piRChain F).H 0 →ₗ[ℚ] (F i).H 0 := fun i =>
    Submodule.mapQ ((piRChain F).bdrySub 0) ((F i).bdrySub 0)
      ((prL i).restrict fun x hx =>
        LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx) i))
      fun _ hx => by
        rcases hx with ⟨w, hw⟩
        exact ⟨w i,
          (hpi (add_sub_cancel_right (0 : ℤ) 1) ((piRChain F).d (0 + 1) w) i).symm.trans
            (congrFun hw i)⟩
  refine LinearEquiv.ofBijective
    { toFun := fun q i => projH i q
      map_add' := fun q₁ q₂ => funext fun i => (projH i).map_add q₁ q₂
      map_smul' := fun r q => Quotient.inductionOn' q fun _ => funext fun _ => rfl }
    ⟨fun q₁ q₂ h => ?_, fun f => ?_⟩
  · refine Quotient.inductionOn₂' q₁ q₂ (fun x y h => ?_) h
    refine (Submodule.Quotient.eq _).mpr ?_
    have hi : ∀ i, ∃ w : (F i).V (0 + 1),
        (F i).bdry 0 w = (x.1 : ∀ j, (F j).V 0) i - (y.1 : ∀ j, (F j).V 0) i :=
      fun i => (Submodule.Quotient.eq _).mp (congrFun h i)
    exact ⟨fun i => Classical.choose (hi i),
      funext fun i =>
        show degCast ℚ (piRChain F).V (add_sub_cancel_right (0 : ℤ) 1)
            ((piRChain F).d (0 + 1) (fun j => Classical.choose (hi j))) i =
          (x.1 : ∀ j, (F j).V 0) i - (y.1 : ∀ j, (F j).V 0) i from
        (hpi (add_sub_cancel_right (0 : ℤ) 1) _ i).trans (Classical.choose_spec (hi i))⟩
  · have hi : ∀ i, ∃ x : LinearMap.ker ((F i).d 0), Submodule.Quotient.mk x = f i :=
      fun i => Quotient.inductionOn' (f i) fun x => ⟨x, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨fun i => (Classical.choose (hi i)).1,
      funext fun i => (Classical.choose (hi i)).2⟩,
      funext fun i => Classical.choose_spec (hi i)⟩

/-- Polynomial localization lemma: in any commutative ring `T`, if
`∑_{j ≤ K} P.coeff j * t^(K - j) = 0` for `P.natDegree ≤ K`, then `C t * X - 1 ∣ P`. -/
lemma poly_CtX_sub_one_dvd {T : Type} [CommRing T] (t : T) (P : Polynomial T) (K : ℕ)
    (hK : P.natDegree ≤ K)
    (hsum : ∑ j ∈ Finset.range (K + 1), P.coeff j * t ^ (K - j) = 0) :
    Polynomial.C t * Polynomial.X - 1 ∣ P := by
  have hterm : ∀ m : ℕ, Polynomial.C t * Polynomial.X - 1 ∣
      (Polynomial.C t * Polynomial.X) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨Polynomial.C t * Polynomial.X * q + 1, ?_⟩
      calc (Polynomial.C t * Polynomial.X) ^ (m + 1) - 1
          = Polynomial.C t * Polynomial.X * ((Polynomial.C t * Polynomial.X) ^ m - 1) +
              (Polynomial.C t * Polynomial.X - 1) := by ring
        _ = (Polynomial.C t * Polynomial.X - 1) * (Polynomial.C t * Polynomial.X * q + 1) := by
          rw [hq]; ring
  have hdiff : Polynomial.C t * Polynomial.X - 1 ∣
      P - Polynomial.C (∑ j ∈ Finset.range (K + 1), P.coeff j * t ^ (K - j)) *
        Polynomial.X ^ K := by
    have hP : P = ∑ j ∈ Finset.range (K + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range' P (K + 1) (Nat.lt_succ_of_le hK)]
      exact Finset.sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
    have hrew : P - Polynomial.C (∑ j ∈ Finset.range (K + 1), P.coeff j * t ^ (K - j)) *
          Polynomial.X ^ K =
        ∑ j ∈ Finset.range (K + 1), (Polynomial.C (P.coeff j) * Polynomial.X ^ j -
          Polynomial.C (P.coeff j * t ^ (K - j)) * Polynomial.X ^ K) := by
      rw [Finset.sum_sub_distrib, ← hP, map_sum, Finset.sum_mul]
    rw [hrew]
    refine Finset.dvd_sum fun j hj => ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hterm (K - j) with ⟨q, hq⟩
    refine ⟨-(Polynomial.C (P.coeff j) * Polynomial.X ^ j * q), ?_⟩
    have hmul : (Polynomial.C t * Polynomial.X) ^ (K - j) * Polynomial.X ^ j =
        Polynomial.C (t ^ (K - j)) * Polynomial.X ^ K := by
      rw [mul_pow, ← map_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hjK]
    calc Polynomial.C (P.coeff j) * Polynomial.X ^ j -
          Polynomial.C (P.coeff j * t ^ (K - j)) * Polynomial.X ^ K
        = -(Polynomial.C (P.coeff j) *
            (((Polynomial.C t * Polynomial.X) ^ (K - j) - 1) * Polynomial.X ^ j)) := by
          rw [sub_mul, one_mul, hmul, map_mul]; ring
      _ = (Polynomial.C t * Polynomial.X - 1) *
          -(Polynomial.C (P.coeff j) * Polynomial.X ^ j * q) := by
          rw [hq]; ring
  simpa [hsum] using hdiff

lemma poly_CtX_sub_one_mul_injective {T : Type} [CommRing T] (t : T) :
    Function.Injective (fun P : Polynomial T => (Polynomial.C t * Polynomial.X - 1) * P) := by
  intro P₁ P₂ (h : (Polynomial.C t * Polynomial.X - 1) * P₁ = _)
  suffices h0 : ∀ Q : Polynomial T, (Polynomial.C t * Polynomial.X - 1) * Q = 0 → Q = 0 by
    exact sub_eq_zero.mp (h0 (P₁ - P₂) (by rw [mul_sub, h, sub_self]))
  intro Q hQ
  ext m
  induction m with
  | zero =>
    have := congrArg (fun f : Polynomial T => f.coeff 0) hQ
    simpa [Polynomial.coeff_mul] using this
  | succ m ih =>
    have := congrArg (fun f : Polynomial T => f.coeff (m + 1)) hQ
    have hcoeff : ((Polynomial.C t * Polynomial.X - 1) * Q).coeff (m + 1) =
        t * Q.coeff m - Q.coeff (m + 1) := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, mul_comm Polynomial.X Q,
        ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
    have h0c : Q.coeff m = 0 := ih
    rw [hcoeff, Polynomial.coeff_zero, h0c, mul_zero, zero_sub, neg_eq_zero] at this
    exact this

/-- `R`-linear equiv `Localization.Away a[X] / (C s * X - 1) ≃ₗ[R] Localization.Away (s * a)`. -/
noncomputable def polyLocQuotEquiv (s a : R) :
    (Polynomial (Localization.Away a) ⧸
      LinearMap.range
        (LinearMap.mulLeft R (Polynomial.C (algebraMap R (Localization.Away a) s) *
          Polynomial.X - 1))) ≃ₗ[R]
      Localization.Away (s * a) := by
  let Ra := Localization.Away a
  let Rsa := Localization.Away (s * a)
  have hua : IsUnit (algebraMap R Rsa a) :=
    IsUnit.of_mul_eq_one (algebraMap R Rsa s * IsLocalization.Away.invSelf (s * a))
      (by rw [← mul_assoc, ← map_mul, mul_comm a s, IsLocalization.Away.mul_invSelf])
  let la : Ra →ₐ[R] Rsa :=
    { IsLocalization.Away.lift a hua with commutes' := IsLocalization.Away.lift_eq a hua }
  let sInv : Rsa := algebraMap R Rsa a * IsLocalization.Away.invSelf (s * a)
  have hsInv : algebraMap R Rsa s * sInv = 1 := by
    dsimp only [sInv]
    rw [← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf]
  let ev : Polynomial Ra →+* Rsa := Polynomial.eval₂RingHom la.toRingHom sInv
  have hev_ker : ∀ P : Polynomial Ra, ev P = 0 ↔
      Polynomial.C (algebraMap R Ra s) * Polynomial.X - 1 ∣ P := by
    intro P
    constructor
    · intro hP
      let N := P.natDegree
      have h1 : algebraMap R Rsa s ^ N * ev P = 0 := by rw [hP, mul_zero]
      have hevsum : algebraMap R Rsa s ^ N * ev P =
          la (∑ j ∈ Finset.range (N + 1), P.coeff j * algebraMap R Ra s ^ (N - j)) := by
        conv_lhs =>
          rw [show ev P = ∑ j ∈ Finset.range (N + 1), la (P.coeff j) * sInv ^ j by
            change P.eval₂ la.toRingHom sInv = _
            exact Polynomial.eval₂_eq_sum_range' la.toRingHom (Nat.lt_succ_self N) sInv]
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcancel : algebraMap R Rsa s ^ N * sInv ^ j = algebraMap R Rsa s ^ (N - j) := by
          conv_lhs => rw [← Nat.sub_add_cancel hjN, pow_add, mul_assoc, ← mul_pow, hsInv,
            one_pow, mul_one]
        rw [map_mul, map_pow, la.commutes, mul_left_comm, hcancel, mul_comm]
      rw [hevsum] at h1
      set u : Ra := ∑ j ∈ Finset.range (N + 1), P.coeff j * algebraMap R Ra s ^ (N - j)
      obtain ⟨⟨p, ⟨_, d, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers a) u
      dsimp only at hp
      have hp0 : algebraMap R Rsa p = 0 := by
        rw [← la.commutes p, ← hp, map_mul, h1, zero_mul]
      obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s * a))
        Rsa p).mp hp0
      dsimp only at hM
      have huM : u * algebraMap R Ra s ^ M = 0 := by
        have hua' : IsUnit (algebraMap R Ra (a ^ (d + M))) :=
          IsLocalization.map_units Ra ⟨a ^ (d + M), Submonoid.pow_mem _ (Submonoid.mem_powers a) _⟩
        refine hua'.mul_right_cancel ?_
        rw [zero_mul]
        calc u * algebraMap R Ra s ^ M * algebraMap R Ra (a ^ (d + M))
            = (u * algebraMap R Ra (a ^ d)) * algebraMap R Ra (s ^ M * a ^ M) := by
              simp only [map_mul, map_pow, pow_add]; ring
          _ = algebraMap R Ra ((s * a) ^ M * p) := by
              rw [hp, ← map_mul]; congr 1; ring
          _ = 0 := by rw [hM, map_zero]
      refine poly_CtX_sub_one_dvd (algebraMap R Ra s) P (N + M) (Nat.le_add_right N M) ?_
      have hsplit : ∑ j ∈ Finset.range (N + M + 1), P.coeff j * algebraMap R Ra s ^ (N + M - j) =
          ∑ j ∈ Finset.range (N + 1), P.coeff j * algebraMap R Ra s ^ (N + M - j) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        have hgt : N < j := by simp only [Finset.mem_range, not_lt] at hj; exact hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [hsplit, ← huM, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc, ← pow_add, show N - j + M = N + M - j by omega]
    · rintro ⟨Q, rfl⟩
      rw [map_mul]
      have h0 : ev (Polynomial.C (algebraMap R Ra s) * Polynomial.X - 1) = 0 := by
        simp [ev, la.commutes, hsInv]
      rw [h0, zero_mul]
  let evR : Polynomial Ra →ₗ[R] Rsa :=
    { toFun := ev
      map_add' := ev.map_add
      map_smul' := fun r P => by
        rw [Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
          show ev (Polynomial.C (algebraMap R Ra r)) = la (algebraMap R Ra r) from
            Polynomial.eval₂_C _ _,
          la.commutes, RingHom.id_apply, Algebra.smul_def] }
  let subR := LinearMap.range
    (LinearMap.mulLeft R (Polynomial.C (algebraMap R Ra s) * Polynomial.X - 1))
  refine LinearEquiv.ofBijective
    (Submodule.liftQ subR evR fun P hP => by
      rcases LinearMap.mem_range.mp hP with ⟨Q, rfl⟩
      exact (hev_ker _).mpr ⟨Q, rfl⟩)
    ⟨fun q₁ q₂ h => ?_, fun z => ?_⟩
  · refine Quotient.inductionOn₂' q₁ q₂ (fun P₁ P₂ h => ?_) h
    refine (Submodule.Quotient.eq _).mpr ?_
    have hdvd : Polynomial.C (algebraMap R Ra s) * Polynomial.X - 1 ∣ P₁ - P₂ :=
      (hev_ker (P₁ - P₂)).mp (by change ev P₁ = ev P₂ at h; rw [map_sub, h, sub_self])
    rcases hdvd with ⟨Q, hQ⟩
    exact ⟨Q, hQ.symm⟩
  · obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (s * a)) z
    dsimp only at hr
    refine ⟨Submodule.Quotient.mk
      (Polynomial.C (algebraMap R Ra r * IsLocalization.Away.invSelf a ^ m) *
        Polynomial.X ^ m), ?_⟩
    have hu : IsUnit (algebraMap R Rsa ((s * a) ^ m)) :=
      IsLocalization.map_units Rsa ⟨(s * a) ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩
    refine hu.mul_right_cancel ?_
    rw [hr]
    change ev (Polynomial.C (algebraMap R Ra r * IsLocalization.Away.invSelf a ^ m) *
      Polynomial.X ^ m) * algebraMap R Rsa ((s * a) ^ m) = algebraMap R Rsa r
    simp only [ev, map_mul, map_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, la.commutes]
    have haInv : la (IsLocalization.Away.invSelf a) * algebraMap R Rsa a = 1 := by
      rw [← la.commutes a, ← map_mul, mul_comm (IsLocalization.Away.invSelf a),
        IsLocalization.Away.mul_invSelf, map_one]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, la.commutes r]
    calc algebraMap R Rsa r * la (IsLocalization.Away.invSelf a) ^ m * sInv ^ m *
          (algebraMap R Rsa s * algebraMap R Rsa a) ^ m
        = algebraMap R Rsa r * (la (IsLocalization.Away.invSelf a) * algebraMap R Rsa a) ^ m *
            (algebraMap R Rsa s * sInv) ^ m := by ring
      _ = algebraMap R Rsa r := by rw [haInv, hsInv, one_pow, mul_one, mul_one]

/-- Natural `R`-chain complex of a connective cdga `B` equipped with `g : Hom AEx B`. -/
noncomputable abbrev cdgaChain {B : ConnCDGA ℚ} (g : Hom AEx B) : RChain where
  V := B.deg
  d := B.d
  d_sq := B.d_sq
  act n :=
    { toFun := fun r => act0 B n (g.f 0 r)
      map_one' := LinearMap.ext fun x => by
        change act0 B n (g.f 0 AEx.one) x = x; rw [g.map_one]; exact cdga_act0_one B n x
      map_mul' := fun r s => LinearMap.ext fun x => by
        have hgm := g.map_mul 0 0 r s
        change act0 B n (g.f (0 + 0) (AEx.mul 0 0 r s)) x =
          act0 B n (g.f 0 r) (act0 B n (g.f 0 s) x)
        rw [hgm]; exact cdga_act0_mul B n _ _ x
      map_zero' := LinearMap.ext fun x => by
        change act0 B n (g.f 0 0) x = 0; rw [map_zero, map_zero]; rfl
      map_add' := fun r s => LinearMap.ext fun x => by
        have hgrs : g.f 0 (r + s) = g.f 0 r + g.f 0 s := (g.f 0).map_add r s
        change act0 B n (g.f 0 (r + s)) x = _; rw [hgrs, (act0 B n).map_add] }
  d_act n r x := cdga_d_act0 B n (g.f 0 r) x

/-- Polynomial `R`-chain complex `C[t]` with degreewise `ℕ →₀ C.V n`. -/
noncomputable abbrev polyChain (C : RChain) : RChain where
  V n := ℕ →₀ C.V n
  d n := Finsupp.mapRange.linearMap (C.d n)
  d_sq n x := by
    ext j; simp [C.d_sq]
  act n :=
    { toFun := fun r => Finsupp.mapRange.linearMap (C.act n r)
      map_one' := by ext j x; simp
      map_mul' := fun r s => by ext j x; simp
      map_zero' := by ext j x; simp
      map_add' := fun r s => by ext j x; simp }
  d_act n r x := by ext j; simp [C.d_act]

noncomputable def polyLocEndo (C : RChain) (s : R) : RChainMap (polyChain C) (polyChain C) where
  f n :=
    Finsupp.lsum ℚ fun j =>
      (Finsupp.lsingle (j + 1)).comp (C.act n s) - Finsupp.lsingle j
  map_d n P := by
    let f0 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (C.act n s) - Finsupp.lsingle j)
    let f1 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (C.act (n - 1) s) - Finsupp.lsingle j)
    change f1 (Finsupp.mapRange.linearMap (C.d n) P) = Finsupp.mapRange.linearMap (C.d n) (f0 P)
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single j x =>
      simp only [f0, f1, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply, map_sub, C.d_act]
  map_act n r P := by
    let f0 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (C.act n s) - Finsupp.lsingle j)
    change f0 (Finsupp.mapRange.linearMap (C.act n r) P) =
      Finsupp.mapRange.linearMap (C.act n r) (f0 P)
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single j x =>
      simp only [f0, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        map_sub]
      congr 2
      change (C.act n s * C.act n r) x = (C.act n r * C.act n s) x
      rw [← map_mul, ← map_mul, mul_comm]

lemma polyChain_map_isQIso {C₁ C₂ : RChain} (α : RChainMap C₁ C₂) (hα : α.IsQIso) :
    (RChainMap.mk (fun n => Finsupp.mapRange.linearMap (α.f n))
      (fun n P => by ext j; simp [polyChain, α.map_d])
      (fun n r P => by ext j; simp [polyChain, α.map_act]) :
        RChainMap (polyChain C₁) (polyChain C₂)).IsQIso := by
  have hpb : ∀ (C : RChain) (n : ℤ) (W : ℕ →₀ C.V (n + 1)) (j : ℕ),
      (polyChain C).bdry n W j = C.bdry n (W j) := by
    intro C n W j
    have hc : ∀ {a b : ℤ} (hab : a = b) (U : (polyChain C).V a),
        degCast ℚ (polyChain C).V hab U j = degCast ℚ C.V hab (U j) := by
      intro a b hab U; cases hab; rfl
    exact hc _ _
  intro n
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ h
    rw [← sub_eq_zero] at h ⊢
    obtain ⟨P, hP⟩ : ∃ P : LinearMap.ker ((polyChain C₁).d n), Submodule.Quotient.mk P = q₁ - q₂ :=
      Quotient.inductionOn' (q₁ - q₂) fun P => ⟨P, rfl⟩
    rw [← map_sub] at h
    rw [← hP] at h ⊢
    rcases (Submodule.Quotient.mk_eq_zero _).mp h with ⟨W, hW⟩
    dsimp only at hW
    have hj : ∀ j : ℕ, ∃ u : C₁.V (n + 1), C₁.bdry n u = P.1 j := fun j => by
      have hPj : C₁.d n (P.1 j) = 0 := by
        exact congrArg (fun U : ℕ →₀ C₁.V (n - 1) => U j) (LinearMap.mem_ker.mp P.2)
      have h0 : α.mapH n (Submodule.Quotient.mk ⟨P.1 j, hPj⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨W j, by
          have := congrArg (fun U : ℕ →₀ C₂.V n => U j) hW
          simpa [hpb] using this⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp ((hα n).1 (h0.trans (map_zero _).symm))
    classical
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨P.1.support.sum fun j => Finsupp.single j (Classical.choose (hj j)), ?_⟩
    ext j
    rw [hpb]
    change C₁.bdry n ((∑ i ∈ P.1.support, Finsupp.single i (Classical.choose (hj i))) j) =
      (P.1 : ℕ →₀ C₁.V n) j
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hmem : j ∈ P.1.support
    · rw [if_pos hmem, Classical.choose_spec (hj j)]
    · rw [if_neg hmem, map_zero, Finsupp.notMem_support_iff.mp hmem]
  · intro q
    refine Quotient.inductionOn' q fun Q => ?_
    have hj : ∀ j : ℕ, ∃ (x : LinearMap.ker (C₁.d n)) (w : C₂.V (n + 1)),
        C₂.bdry n w = Q.1 j - α.f n x.1 := fun j => by
      have hQj : C₂.d n ((Q.1 : ℕ →₀ C₂.V n) j) = 0 := by
        have h0 : (polyChain C₂).d n Q.1 = 0 := LinearMap.mem_ker.mp Q.2
        exact congrArg (fun U : ℕ →₀ C₂.V (n - 1) => U j) h0
      obtain ⟨q₀, hq₀⟩ := (hα n).2 (Submodule.Quotient.mk ⟨Q.1 j, hQj⟩)
      obtain ⟨x, rfl⟩ : ∃ x : LinearMap.ker (C₁.d n), Submodule.Quotient.mk x = q₀ :=
        Quotient.inductionOn' q₀ fun x => ⟨x, rfl⟩
      rcases (Submodule.Quotient.eq _).mp hq₀.symm with ⟨w, hw⟩
      exact ⟨x, w, hw⟩
    classical
    let P : ℕ →₀ C₁.V n := Q.1.support.sum fun j => Finsupp.single j (Classical.choose (hj j)).1
    have hP : (polyChain C₁).d n P = 0 := by
      ext j
      simp only [polyChain, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, P,
        Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs
      · exact LinearMap.mem_ker.mp (Classical.choose (hj j)).2
      · exact map_zero _
    refine ⟨Submodule.Quotient.mk ⟨P, hP⟩, ?_⟩
    symm
    refine (Submodule.Quotient.eq _).mpr
      ⟨Q.1.support.sum fun j =>
        Finsupp.single j (Classical.choose (Classical.choose_spec (hj j))), ?_⟩
    ext j
    rw [hpb]
    change (C₂.bdry n) ((Q.1.support.sum fun i =>
        Finsupp.single i (Classical.choose (Classical.choose_spec (hj i)))) j) =
      (Q.1 : ℕ →₀ C₂.V n) j - α.f n (P j)
    simp only [P, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hmem : j ∈ (Q.1 : ℕ →₀ C₂.V n).support
    · rw [if_pos hmem, if_pos hmem, Classical.choose_spec (Classical.choose_spec (hj j))]
    · rw [if_neg hmem, if_neg hmem, map_zero, map_zero,
        Finsupp.notMem_support_iff.mp hmem, sub_self]

lemma q_chainMap_isQIso {B' : ConnCDGA ℚ} {g : Hom AEx B'} {q : Hom B' BEx}
    (hqg : q.comp g = fEx) (hq : IsQuasiIso q) :
    (RChainMap.mk q.f q.map_d (fun n r x => by
      change q.f n (degCast ℚ B'.deg (zero_add n) (B'.mul 0 n (g.f 0 r) x)) =
        degCast ℚ BEx.deg (zero_add n) (BEx.mul 0 n (fEx.f 0 r) (q.f n x))
      rw [degCast_nat q.f, q.map_mul, ← show (q.comp g).f 0 r = fEx.f 0 r from
        by rw [hqg]]; rfl) : RChainMap (cdgaChain g) (cdgaChain fEx)).IsQIso := by
  intro n
  match n with
  | Int.ofNat m => exact hq m
  | Int.negSucc m =>
    have h1 : Subsingleton ((cdgaChain g).V (Int.negSucc m)) :=
      B'.connective _ (Int.negSucc_lt_zero m)
    have h2 : Subsingleton ((cdgaChain fEx).V (Int.negSucc m)) :=
      BEx.connective _ (Int.negSucc_lt_zero m)
    have hq1 : Subsingleton ((cdgaChain g).H (Int.negSucc m)) :=
      ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
        congrArg (Submodule.Quotient.mk (p := (cdgaChain g).bdrySub _))
          (Subtype.ext (@Subsingleton.elim _ h1 x.1 y.1))⟩
    have hq2 : Subsingleton ((cdgaChain fEx).H (Int.negSucc m)) :=
      ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
        congrArg (Submodule.Quotient.mk (p := (cdgaChain fEx).bdrySub _))
          (Subtype.ext (@Subsingleton.elim _ h2 x.1 y.1))⟩
    exact ⟨fun _ _ _ => @Subsingleton.elim _ hq1 _ _, fun y => ⟨0, @Subsingleton.elim _ hq2 _ y⟩⟩

/-- Linear packaging of `toPoly` on `ℕ →₀ T`. -/
noncomputable def toPoly {T : Type} [CommRing T] (P : ℕ →₀ T) : Polynomial T :=
  ⟨⟨P.support, P.toFun, P.mem_support_toFun⟩⟩

@[simp] lemma toPoly_coeff {T : Type} [CommRing T] (P : ℕ →₀ T) (i : ℕ) :
    (toPoly P).coeff i = P i := rfl

@[simp] lemma toPoly_zero {T : Type} [CommRing T] : toPoly (0 : ℕ →₀ T) = 0 := by ext i; rfl

@[simp] lemma toPoly_add {T : Type} [CommRing T] (P Q : ℕ →₀ T) :
    toPoly (P + Q) = toPoly P + toPoly Q := by ext i; rfl

@[simp] lemma toPoly_sub {T : Type} [CommRing T] (P Q : ℕ →₀ T) :
    toPoly (P - Q) = toPoly P - toPoly Q := by
  ext i; simp only [Polynomial.coeff_sub, toPoly_coeff, Finsupp.coe_sub, Pi.sub_apply]

@[simp] lemma toPoly_single {T : Type} [CommRing T] (j : ℕ) (a : T) :
    toPoly (Finsupp.single j a) = Polynomial.monomial j a := by ext i; rfl

noncomputable def fromPoly {T : Type} [CommRing T] (P : Polynomial T) : ℕ →₀ T :=
  ⟨P.support, P.coeff, fun _ => Polynomial.mem_support_iff⟩

@[simp] lemma fromPoly_apply {T : Type} [CommRing T] (P : Polynomial T) (i : ℕ) :
    fromPoly P i = P.coeff i := rfl

@[simp] lemma toPoly_fromPoly {T : Type} [CommRing T] (P : Polynomial T) :
    toPoly (fromPoly P) = P := by ext i; rfl

lemma toPoly_injective {T : Type} [CommRing T] : Function.Injective (toPoly (T := T)) :=
  fun _ _ h => Finsupp.ext fun i => congrArg (fun f : Polynomial T => f.coeff i) h

lemma u_toPoly_S (s : R) (P : ℕ →₀ S) :
    toPoly (T := S) ((polyLocEndo (cdgaChain fEx) s).f 0 P) =
      (Polynomial.C (ιS s) * Polynomial.X - 1) * toPoly (T := S) P := by
  let g0 : (ℕ →₀ S) →ₗ[ℚ] (ℕ →₀ S) := (polyLocEndo (cdgaChain fEx) s).f 0
  change toPoly (T := S) (g0 P) = (Polynomial.C (ιS s) * Polynomial.X - 1) * toPoly (T := S) P
  induction P using Finsupp.induction_linear with
  | zero => rw [map_zero, toPoly_zero, mul_zero]
  | add P₁ P₂ h₁ h₂ => rw [map_add, toPoly_add, h₁, h₂, toPoly_add, mul_add]
  | single j a =>
    have hs : g0 (Finsupp.single j a) = Finsupp.single (j + 1) (ιS s * a) - Finsupp.single j a := by
      let step : ℕ → S →ₗ[ℚ] (ℕ →₀ S) := fun k =>
        (Finsupp.lsingle (k + 1)).comp ((cdgaChain fEx).act 0 s) - Finsupp.lsingle k
      change (Finsupp.single j a).sum (fun k x => step k x) = _
      refine (@Finsupp.sum_single_index ℕ S (ℕ →₀ S) _ _ j a
        (fun k x => step k x) (map_zero (step j))).trans ?_
      simp only [step, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact congrArg (fun z : S => Finsupp.single (j + 1) z - Finsupp.single j a)
        (degCast_self_cdga BEx (zero_add 0) (ιS s * a))
    rw [hs, toPoly_sub, toPoly_single, toPoly_single, sub_mul, one_mul, mul_assoc,
      Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]

/-- Homology of `mappingCone (polyLocEndo (cdgaChain fEx) s)` for any `s : R`. -/
lemma bex_polyLocCone_posExact (s : R) :
    (mappingCone (polyLocEndo (cdgaChain fEx) s)).PosExact := by
  let C := polyChain (cdgaChain fEx)
  let u := polyLocEndo (cdgaChain fEx) s
  have hsub : ∀ {m : ℤ}, m ≠ 0 → Subsingleton (C.V m) := fun {m} hm => by
    haveI : Subsingleton (BEx.deg m) := bex_subsingleton hm
    exact inferInstanceAs (Subsingleton (ℕ →₀ BEx.deg m))
  have htoPoly : ∀ P : ℕ →₀ S,
      toPoly (T := S) (u.f 0 P) = (Polynomial.C (ιS s) * Polynomial.X - 1) * toPoly (T := S) P :=
    u_toPoly_S s
  intro n hn z hz
  by_cases hn1 : n = 1
  · subst hn1
    rcases z with ⟨P, Q⟩
    have hQ : Q = 0 := @Subsingleton.elim _ (hsub (by omega)) _ _
    have huP : u.f 0 P = 0 := by
      have := congrArg Prod.snd hz
      dsimp only [C, mappingCone, LinearMap.coe_mk, AddHom.coe_mk] at this
      simpa [hQ] using this
    have hP0 : (P : ℕ →₀ S) = 0 := by
      have hpoly : (Polynomial.C (ιS s) * Polynomial.X - 1) * toPoly (T := S) P = 0 := by
        exact (htoPoly P).symm.trans
          (by change toPoly (T := S) (u.f 0 P) = 0; rw [huP]; exact toPoly_zero)
      have h0 := poly_CtX_sub_one_mul_injective (ιS s) (hpoly.trans (mul_zero _).symm)
      exact toPoly_injective (h0.trans toPoly_zero.symm)
    exact ⟨0, by rw [map_zero]; exact Prod.ext hP0.symm hQ.symm⟩
  · have hz1 : z.1 = 0 := @Subsingleton.elim _ (hsub (by omega)) _ _
    have hz2 : z.2 = 0 := @Subsingleton.elim _ (hsub hn) _ _
    exact ⟨0, by rw [map_zero]; exact Prod.ext hz1.symm hz2.symm⟩

noncomputable def bex_polyLocCone_H0Equiv (s : R) :
    (mappingCone (polyLocEndo (cdgaChain fEx) s)).H 0 ≃ₗ[R]
      (Localization.Away (s * xR) × Localization.Away (s * yR)) := by
  let C := polyChain (cdgaChain fEx)
  let u := polyLocEndo (cdgaChain fEx) s
  let K := mappingCone u
  have htoPoly : ∀ P : ℕ →₀ S,
      toPoly (T := S) (u.f 0 P) = (Polynomial.C (ιS s) * Polynomial.X - 1) * toPoly (T := S) P :=
    u_toPoly_S s
  let qx := Polynomial Rx ⧸
    LinearMap.range (LinearMap.mulLeft R (Polynomial.C (algebraMap R Rx s) * Polynomial.X - 1))
  let qy := Polynomial Ry ⧸
    LinearMap.range (LinearMap.mulLeft R (Polynomial.C (algebraMap R Ry s) * Polynomial.X - 1))
  let π₁ : S →+* Rx := RingHom.fst Rx Ry
  let π₂ : S →+* Ry := RingHom.snd Rx Ry
  let toPair : K.V 0 →ₗ[ℚ] qx × qy :=
    { toFun := fun p =>
        (Submodule.Quotient.mk ((toPoly (T := S) p.2).map π₁),
          Submodule.Quotient.mk ((toPoly (T := S) p.2).map π₂))
      map_add' := fun p₁ p₂ => by
        have h : toPoly (T := S) ((p₁.2 : ℕ →₀ S) + (p₂.2 : ℕ →₀ S)) =
            toPoly (T := S) p₁.2 + toPoly (T := S) p₂.2 := toPoly_add (T := S) p₁.2 p₂.2
        refine Prod.ext
          (by change Submodule.Quotient.mk ((toPoly (T := S) ((p₁.2 : ℕ →₀ S) + p₂.2)).map π₁) = _
              rw [h, Polynomial.map_add, Submodule.Quotient.mk_add]; rfl)
          (by change Submodule.Quotient.mk ((toPoly (T := S) ((p₁.2 : ℕ →₀ S) + p₂.2)).map π₂) = _
              rw [h, Polynomial.map_add, Submodule.Quotient.mk_add]; rfl)
      map_smul' := fun c p => by
        have h1 : (toPoly (T := S) (c • (p.2 : ℕ →₀ S))).map π₁ =
            c • (toPoly (T := S) p.2).map π₁ := by
          ext j; simp only [Polynomial.coeff_map, toPoly_coeff, Finsupp.coe_smul, Pi.smul_apply,
            Polynomial.coeff_smul, π₁, RingHom.coe_fst, Prod.smul_fst]; rfl
        have h2 : (toPoly (T := S) (c • (p.2 : ℕ →₀ S))).map π₂ =
            c • (toPoly (T := S) p.2).map π₂ := by
          ext j; simp only [Polynomial.coeff_map, toPoly_coeff, Finsupp.coe_smul, Pi.smul_apply,
            Polynomial.coeff_smul, π₂, RingHom.coe_snd, Prod.smul_snd]; rfl
        exact Prod.ext
          (by change Submodule.Quotient.mk ((toPoly (T := S) (c • (p.2 : ℕ →₀ S))).map π₁) =
                c • Submodule.Quotient.mk ((toPoly (T := S) p.2).map π₁)
              rw [h1, Submodule.Quotient.mk_smul])
          (by change Submodule.Quotient.mk ((toPoly (T := S) (c • (p.2 : ℕ →₀ S))).map π₂) =
                c • Submodule.Quotient.mk ((toPoly (T := S) p.2).map π₂)
              rw [h2, Submodule.Quotient.mk_smul]) }
  have hsub_neg : Subsingleton (C.V (0 - 1)) := by
    haveI : Subsingleton (BEx.deg (0 - 1)) := bex_subsingleton (n := 0 - 1) (by omega)
    exact inferInstanceAs (Subsingleton (ℕ →₀ BEx.deg (0 - 1)))
  have hsub_one : Subsingleton (C.V (0 + 1)) := by
    haveI : Subsingleton (BEx.deg (0 + 1)) := bex_subsingleton (n := 0 + 1) (by omega)
    exact inferInstanceAs (Subsingleton (ℕ →₀ BEx.deg (0 + 1)))
  have hbdry : ∀ w : K.V (0 + 1), (K.bdry 0 w).2 = u.f 0 w.1 := by
    intro w
    rw [mappingCone_bdry]
    have hw2 : w.2 = 0 := @Subsingleton.elim _ hsub_one _ _
    simp [hw2]
  let desc : K.H 0 →ₗ[ℚ] qx × qy :=
    Submodule.liftQ (K.bdrySub 0) (toPair.comp (LinearMap.ker (K.d 0)).subtype) fun x hx => by
      rcases hx with ⟨w, hw⟩
      have hx2 : (x.1.2 : ℕ →₀ S) = u.f 0 w.1 := (congrArg Prod.snd hw).symm.trans (hbdry w)
      change (Submodule.Quotient.mk ((toPoly (T := S) x.1.2).map π₁),
        Submodule.Quotient.mk ((toPoly (T := S) x.1.2).map π₂)) = (0, 0)
      rw [hx2, htoPoly w.1]
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
        ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
      · refine ⟨(toPoly (T := S) w.1).map π₁, ?_⟩
        simp [Polynomial.map_mul, Polynomial.map_sub, π₁, ιS]
      · refine ⟨(toPoly (T := S) w.1).map π₂, ?_⟩
        simp [Polynomial.map_mul, Polynomial.map_sub, π₂, ιS]
  let descR : K.H 0 →ₗ[R] qx × qy :=
    { toFun := desc
      map_add' := desc.map_add
      map_smul' := fun r q => Quotient.inductionOn' q fun x => by
        have h1 : (toPoly (T := S) (C.act 0 r x.1.2)).map π₁ =
            r • (toPoly (T := S) x.1.2).map π₁ := by
          ext j
          let x2 : ℕ →₀ S := x.1.2
          simp only [Polynomial.coeff_map, Polynomial.coeff_smul]
          exact (congrArg Prod.fst (degCast_self_cdga BEx (zero_add 0) (ιS r * x2 j))).trans
            (Algebra.smul_def r (x2 j).1).symm
        have h2 : (toPoly (T := S) (C.act 0 r x.1.2)).map π₂ =
            r • (toPoly (T := S) x.1.2).map π₂ := by
          ext j
          let x2 : ℕ →₀ S := x.1.2
          simp only [Polynomial.coeff_map, Polynomial.coeff_smul]
          exact (congrArg Prod.snd (degCast_self_cdga BEx (zero_add 0) (ιS r * x2 j))).trans
            (Algebra.smul_def r (x2 j).2).symm
        exact Prod.ext (congrArg Submodule.Quotient.mk h1) (congrArg Submodule.Quotient.mk h2) }
  let combine : Polynomial Rx → Polynomial Ry → (ℕ →₀ S) := fun P₁ P₂ =>
    (fromPoly P₁).mapRange (fun a => (a, (0 : Ry))) rfl +
      (fromPoly P₂).mapRange (fun b => ((0 : Rx), b)) rfl
  have hcomb1 : ∀ P₁ P₂, (toPoly (T := S) (combine P₁ P₂)).map π₁ = P₁ := by
    intro P₁ P₂; ext j; simp [combine, π₁]
  have hcomb2 : ∀ P₁ P₂, (toPoly (T := S) (combine P₁ P₂)).map π₂ = P₂ := by
    intro P₁ P₂; ext j; simp [combine, π₂]
  have e1 : K.H 0 ≃ₗ[R] qx × qy := LinearEquiv.ofBijective descR
    ⟨fun q₁ q₂ h => by
        rw [← sub_eq_zero, ← map_sub] at h
        rw [← sub_eq_zero]
        obtain ⟨x, hx⟩ : ∃ x : LinearMap.ker (K.d 0),
            Submodule.Quotient.mk (p := K.bdrySub 0) x = q₁ - q₂ :=
          Quotient.inductionOn' (q₁ - q₂) fun x => ⟨x, rfl⟩
        rw [← hx] at h ⊢
        rcases LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h))
          with ⟨Q₁, hQ₁⟩
        rcases LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd h))
          with ⟨Q₂, hQ₂⟩
        refine (Submodule.Quotient.mk_eq_zero (K.bdrySub 0)).mpr ⟨(combine Q₁ Q₂, 0), ?_⟩
        refine Prod.ext (@Subsingleton.elim _ hsub_neg _ _) ?_
        rw [hbdry]
        apply toPoly_injective (T := S)
        change toPoly (T := S) (u.f 0 (combine Q₁ Q₂)) = toPoly (T := S) x.1.2
        refine (htoPoly (combine Q₁ Q₂)).trans ?_
        ext j
        · have h1 := congrArg (fun f : Polynomial Rx => f.coeff j) hQ₁
          have hm : ((Polynomial.C (ιS s) * Polynomial.X - 1) *
              toPoly (T := S) (combine Q₁ Q₂)).map π₁ =
              (Polynomial.C (algebraMap R Rx s) * Polynomial.X - 1) * Q₁ := by
            simp [Polynomial.map_mul, Polynomial.map_sub, hcomb1, π₁, ιS]
          have hc := congrArg (fun f : Polynomial Rx => f.coeff j) hm
          simp only [Polynomial.coeff_map, π₁, RingHom.coe_fst] at h1 hc
          exact hc.trans h1
        · have h2 := congrArg (fun f : Polynomial Ry => f.coeff j) hQ₂
          have hm : ((Polynomial.C (ιS s) * Polynomial.X - 1) *
              toPoly (T := S) (combine Q₁ Q₂)).map π₂ =
              (Polynomial.C (algebraMap R Ry s) * Polynomial.X - 1) * Q₂ := by
            simp [Polynomial.map_mul, Polynomial.map_sub, hcomb2, π₂, ιS]
          have hc := congrArg (fun f : Polynomial Ry => f.coeff j) hm
          simp only [Polynomial.coeff_map, π₂, RingHom.coe_snd] at h2 hc
          exact hc.trans h2,
      fun y => by
        obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Polynomial Rx, Submodule.Quotient.mk P₁ = y.1 :=
          Quotient.inductionOn' y.1 fun P₁ => ⟨P₁, rfl⟩
        obtain ⟨P₂, hP₂⟩ : ∃ P₂ : Polynomial Ry, Submodule.Quotient.mk P₂ = y.2 :=
          Quotient.inductionOn' y.2 fun P₂ => ⟨P₂, rfl⟩
        have hcyc : K.d 0 (0, combine P₁ P₂) = 0 :=
          Prod.ext (by change -C.d (0 - 1) 0 = 0; rw [map_zero, neg_zero])
            (@Subsingleton.elim _ hsub_neg _ _)
        refine ⟨Submodule.Quotient.mk ⟨(0, combine P₁ P₂), hcyc⟩, ?_⟩
        exact Prod.ext
          (by change Submodule.Quotient.mk ((toPoly (combine P₁ P₂)).map π₁) = y.1
              rw [hcomb1, hP₁])
          (by change Submodule.Quotient.mk ((toPoly (combine P₁ P₂)).map π₂) = y.2
              rw [hcomb2, hP₂])⟩
  exact e1.trans ((polyLocQuotEquiv s xR).prodCongr (polyLocQuotEquiv s yR))

/-! ### Section 6: DG `AEx`-modules, `DGTensorSpace`, K-flatness, and localization modules -/

structure DGModHom {A : ConnCDGA ℚ} (M₁ M₂ : DGMod A) where
  f : ∀ n : ℤ, M₁.deg n →ₗ[ℚ] M₂.deg n
  map_d : ∀ (n : ℤ) (x : M₁.deg n), f (n - 1) (M₁.d n x) = M₂.d n (f n x)
  map_smulA : ∀ (p q : ℤ) (a : A.deg p) (x : M₁.deg q),
    f (p + q) (M₁.smulA p q a x) = M₂.smulA p q a (f q x)

noncomputable abbrev dgModChain (M : DGMod AEx) : RChain where
  V := M.deg
  d := M.d
  d_sq := M.d_sq
  act n :=
    { toFun := fun r => (degCast ℚ M.deg (zero_add n)).comp (M.smulA 0 n r)
      map_one' := LinearMap.ext fun x => M.one_smulA n x
      map_mul' := fun r s => LinearMap.ext fun x => by
        have h := congrArg (degCast ℚ M.deg ((zero_add (0 + n)).trans (zero_add n)))
          (M.mul_smulA 0 0 n r s x)
        rw [degCast_trans] at h
        have hr : ∀ {a b : ℤ} (hab : a = b) (u : M.deg a),
            degCast ℚ M.deg ((congrArg (0 + ·) hab).trans (zero_add b)) (M.smulA 0 a r u) =
              degCast ℚ M.deg (zero_add b) (M.smulA 0 b r (degCast ℚ M.deg hab u)) := by
          intro a b hab u; cases hab; rfl
        exact h.trans (hr (zero_add n) (M.smulA 0 n s x))
      map_zero' := LinearMap.ext fun x => by
        change degCast ℚ M.deg (zero_add n) ((M.smulA 0 n 0) x) = 0
        rw [map_zero, LinearMap.zero_apply, map_zero]
      map_add' := fun r s => LinearMap.ext fun x => by
        change degCast ℚ M.deg (zero_add n) ((M.smulA 0 n (r + s)) x) = _
        have hm : M.smulA 0 n (r + s) = M.smulA 0 n r + M.smulA 0 n s := (M.smulA 0 n).map_add r s
        rw [hm, LinearMap.add_apply, map_add]; rfl }
  d_act n r x := by
    have hd : ∀ {a b : ℤ} (hab : a = b) (u : M.deg a),
        M.d b (degCast ℚ M.deg hab u) = degCast ℚ M.deg (congrArg (· - 1) hab) (M.d a u) := by
      intro a b hab u; cases hab; rfl
    change M.d n (degCast ℚ M.deg (zero_add n) (M.smulA 0 n r x)) =
      degCast ℚ M.deg (zero_add (n - 1)) (M.smulA 0 (n - 1) r (M.d n x))
    rw [hd, M.d_smulA 0 n r x, show AEx.d 0 r = 0 from rfl, (M.smulA (0 - 1) n).map_zero]
    simp [paritySign_zero]

noncomputable def dgModHomChain {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) :
    RChainMap (dgModChain M₁) (dgModChain M₂) where
  f := φ.f
  map_d := φ.map_d
  map_act n r x := by
    have hs := φ.map_smulA 0 n r x
    change φ.f n (degCast ℚ M₁.deg (zero_add n) (M₁.smulA 0 n r x)) =
      degCast ℚ M₂.deg (zero_add n) (M₂.smulA 0 n r (φ.f n x))
    rw [degCast_nat φ.f, hs]

noncomputable def coneDGModD {A : ConnCDGA ℚ} {M₁ M₂ : DGMod A} (φ : DGModHom M₁ M₂) (n : ℤ) :
    M₁.deg (n - 1) × M₂.deg n →ₗ[ℚ] M₁.deg (n - 1 - 1) × M₂.deg (n - 1) where
  toFun p := (-M₁.d (n - 1) p.1, φ.f (n - 1) p.1 + M₂.d n p.2)
  map_add' p₁ p₂ := by ext <;> simp <;> abel
  map_smul' c p := by ext <;> simp [smul_add]

noncomputable def coneDGModSmulA {A : ConnCDGA ℚ} (M₁ M₂ : DGMod A) (r q : ℤ) :
    A.deg r →ₗ[ℚ] M₁.deg (q - 1) × M₂.deg q →ₗ[ℚ] M₁.deg (r + q - 1) × M₂.deg (r + q) where
  toFun a :=
    { toFun := fun p =>
        (paritySign ℚ r •
          degCast ℚ M₁.deg (add_sub_assoc r q 1).symm (M₁.smulA r (q - 1) a p.1),
          M₂.smulA r q a p.2)
      map_add' := fun p₁ p₂ => by ext <;> simp [smul_add]
      map_smul' := fun c p => by ext <;> simp [smul_comm (paritySign ℚ r) c] }
  map_add' a₁ a₂ := by ext p <;> simp [smul_add]
  map_smul' c a := by ext p <;> simp [smul_comm (paritySign ℚ r) c]

noncomputable abbrev coneDGMod {A : ConnCDGA ℚ} {M₁ M₂ : DGMod A} (φ : DGModHom M₁ M₂) :
    DGMod A where
  deg n := M₁.deg (n - 1) × M₂.deg n
  d := coneDGModD φ
  d_sq n p := by ext <;> simp [coneDGModD, M₁.d_sq, M₂.d_sq, φ.map_d]
  smulA := coneDGModSmulA M₁ M₂
  one_smulA q p := by
    have hpair : ∀ {a b : ℤ} (hab : a = b) (u : M₁.deg (a - 1)) (v : M₂.deg a),
        degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) hab (u, v) =
          (degCast ℚ M₁.deg (congrArg (· - 1) hab) u, degCast ℚ M₂.deg hab v) := by
      intro a b hab u v; cases hab; rfl
    refine (hpair (zero_add q) _ _).trans (Prod.ext ?_ (M₂.one_smulA q p.2))
    dsimp only
    rw [paritySign_zero, one_smul, degCast_trans]
    exact M₁.one_smulA (q - 1) p.1
  mul_smulA p q r a b x := by
    have hpair : ∀ {u v : ℤ} (huv : u = v) (y : M₁.deg (u - 1)) (z : M₂.deg u),
        degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) huv (y, z) =
          (degCast ℚ M₁.deg (congrArg (· - 1) huv) y, degCast ℚ M₂.deg huv z) := by
      intro u v huv y z; cases huv; rfl
    have hsm : ∀ {u v : ℤ} (huv : u = v) (y : M₁.deg u),
        M₁.smulA p v a (degCast ℚ M₁.deg huv y) =
          degCast ℚ M₁.deg (congrArg (p + ·) huv) (M₁.smulA p u a y) := by
      intro u v huv y; cases huv; rfl
    have h1 := hpair (add_assoc p q r)
      (paritySign ℚ (p + q) • degCast ℚ M₁.deg (add_sub_assoc (p + q) r 1).symm
        (M₁.smulA (p + q) (r - 1) (A.mul p q a b) x.1))
      (M₂.smulA (p + q) r (A.mul p q a b) x.2)
    refine h1.trans (Prod.ext ?_ (M₂.mul_smulA p q r a b x.2))
    dsimp only [coneDGModSmulA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_smul, paritySign_add, mul_smul, degCast_trans, map_smul, map_smul, hsm,
      degCast_trans, ← M₁.mul_smulA, degCast_trans]
  d_smulA r q a x := by
    have hpair : ∀ {u v : ℤ} (huv : u = v) (y : M₁.deg (u - 1)) (z : M₂.deg u),
        degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) huv (y, z) =
          (degCast ℚ M₁.deg (congrArg (· - 1) huv) y, degCast ℚ M₂.deg huv z) := by
      intro u v huv y z; cases huv; rfl
    have hd : ∀ {u v : ℤ} (huv : u = v) (y : M₁.deg u),
        M₁.d v (degCast ℚ M₁.deg huv y) = degCast ℚ M₁.deg (congrArg (· - 1) huv) (M₁.d u y) := by
      intro u v huv y; cases huv; rfl
    have h1 := hpair (sub_add_eq_add_sub r 1 q)
      (paritySign ℚ (r - 1) • degCast ℚ M₁.deg (add_sub_assoc (r - 1) q 1).symm
        (M₁.smulA (r - 1) (q - 1) (A.d r a) x.1))
      (M₂.smulA (r - 1) q (A.d r a) x.2)
    have h2 := hpair (add_sub_assoc r q 1).symm
      (paritySign ℚ r • degCast ℚ M₁.deg (add_sub_assoc r (q - 1) 1).symm
        (M₁.smulA r (q - 1 - 1) a (-M₁.d (q - 1) x.1)))
      (M₂.smulA r (q - 1) a (φ.f (q - 1) x.1 + M₂.d q x.2))
    refine Prod.ext ?_ ?_
    · dsimp only [coneDGModD, coneDGModSmulA, LinearMap.coe_mk, AddHom.coe_mk]
      change -M₁.d _ _ =
        (degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) (sub_add_eq_add_sub r 1 q) _).1 +
          paritySign ℚ r •
            (degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) (add_sub_assoc r q 1).symm _).1
      rw [h1, h2]; dsimp only
      simp only [map_smul, map_neg, hd, M₁.d_smulA, map_add, degCast_trans, smul_add,
        neg_add_rev, paritySign_smul_self, smul_neg, paritySign_sub, paritySign_one]
      rw [mul_neg, mul_one, neg_smul]; exact add_comm _ _
    · dsimp only [coneDGModD, coneDGModSmulA, LinearMap.coe_mk, AddHom.coe_mk]
      change φ.f _ _ + M₂.d _ _ =
        (degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) (sub_add_eq_add_sub r 1 q) _).2 +
          paritySign ℚ r •
            (degCast ℚ (fun n => M₁.deg (n - 1) × M₂.deg n) (add_sub_assoc r q 1).symm _).2
      rw [h1, h2]; dsimp only
      simp only [map_smul, degCast_nat φ.f, φ.map_smulA, M₂.d_smulA, map_add, smul_add]
      abel

/-- Homogeneous class `[m ⊗ b]` in `DGTensorSpace g M n`. -/
noncomputable def mkDGT {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (m : M.deg p) (b : B.deg q) : DGTensorSpace g M n :=
  Submodule.Quotient.mk (Finsupp.single ⟨p, q, h, m, b⟩ 1)

lemma mkDGT_add_left {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (m₁ m₂ : M.deg p) (b : B.deg q) :
    mkDGT g M p q n h (m₁ + m₂) b = mkDGT g M p q n h m₁ b + mkDGT g M p q n h m₂ b := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inl ⟨p, q, h, m₁, m₂, b, rfl⟩))

lemma mkDGT_smul_left {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (c : ℚ) (m : M.deg p) (b : B.deg q) :
    mkDGT g M p q n h (c • m) b = c • mkDGT g M p q n h m b := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inl ⟨p, q, h, c, m, b, rfl⟩)))

lemma mkDGT_add_right {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (m : M.deg p) (b₁ b₂ : B.deg q) :
    mkDGT g M p q n h m (b₁ + b₂) = mkDGT g M p q n h m b₁ + mkDGT g M p q n h m b₂ := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨p, q, h, m, b₁, b₂, rfl⟩))))

lemma mkDGT_smul_right {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (c : ℚ) (m : M.deg p) (b : B.deg q) :
    mkDGT g M p q n h m (c • b) = c • mkDGT g M p q n h m b := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, h, c, m, b, rfl⟩)))))

lemma mkDGT_zero_left {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (b : B.deg q) : mkDGT g M p q n h 0 b = 0 := by
  simpa using mkDGT_smul_left g M p q n h 0 0 b

lemma mkDGT_zero_right {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (m : M.deg p) : mkDGT g M p q n h m 0 = 0 := by
  simpa using mkDGT_smul_right g M p q n h 0 m 0

lemma mkDGT_smulA {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (r p q n : ℤ) (h₁ : r + p + q = n) (h₂ : p + (r + q) = n)
    (a : A.deg r) (m : M.deg p) (b : B.deg q) :
    mkDGT g M (r + p) q n h₁ (M.smulA r p a m) b =
      koszulSign ℚ r p • mkDGT g M p (r + q) n h₂ m (B.mul r q (g.f r a) b) := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, p, q, h₁, h₂, a, m, b, rfl⟩)))))

lemma mkDGT_degCast_left {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    {p p' : ℤ} (hp : p = p') (q n : ℤ) (h : p' + q = n) (m : M.deg p) (b : B.deg q) :
    mkDGT g M p' q n h (degCast ℚ M.deg hp m) b =
      mkDGT g M p q n (by omega) m b := by
  cases hp; rfl

lemma mkDGT_degCast_right {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p : ℤ) {q q' : ℤ} (hq : q = q') (n : ℤ) (h : p + q' = n) (m : M.deg p) (b : B.deg q) :
    mkDGT g M p q' n h m (degCast ℚ B.deg hq b) =
      mkDGT g M p q n (by omega) m b := by
  cases hq; rfl

/-- Universal lift out of `DGTensorSpace g M n`. -/
noncomputable def liftDGT {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A) (n : ℤ)
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (F : ∀ (p q : ℤ) (h : p + q = n), M.deg p →ₗ[ℚ] B.deg q →ₗ[ℚ] W)
    (hbal : ∀ (r p q : ℤ) (h₁ : r + p + q = n) (h₂ : p + (r + q) = n)
      (a : A.deg r) (m : M.deg p) (b : B.deg q),
      F (r + p) q h₁ (M.smulA r p a m) b =
        koszulSign ℚ r p • F p (r + q) h₂ m (B.mul r q (g.f r a) b)) :
    DGTensorSpace g M n →ₗ[ℚ] W :=
  Submodule.liftQ (dgTensorRel g M n)
    (Finsupp.linearCombination ℚ fun x => F x.p x.q x.hpq x.m x.b)
    (Submodule.span_le.mpr fun v hv => by
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hv ⊢
      rcases hv with ⟨p, q, h, m₁, m₂, b, rfl⟩ | ⟨p, q, h, c, m, b, rfl⟩ |
          ⟨p, q, h, m, b₁, b₂, rfl⟩ | ⟨p, q, h, c, m, b, rfl⟩ |
          ⟨r, p, q, h₁, h₂, a, m, b, rfl⟩
      · simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_add,
          LinearMap.add_apply]; abel
      · simp only [map_sub, map_smul, Finsupp.linearCombination_single, one_smul, map_smul,
          LinearMap.smul_apply, sub_self]
      · simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_add]; abel
      · simp only [map_sub, map_smul, Finsupp.linearCombination_single, one_smul, map_smul,
          sub_self]
      · rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul, hbal r p q h₁ h₂ a m b, sub_self])

@[simp]
lemma liftDGT_mk {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A) (n : ℤ)
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (F : ∀ (p q : ℤ) (h : p + q = n), M.deg p →ₗ[ℚ] B.deg q →ₗ[ℚ] W) (hbal)
    (p q : ℤ) (h : p + q = n) (m : M.deg p) (b : B.deg q) :
    liftDGT g M n F hbal (mkDGT g M p q n h m b) = F p q h m b := by
  change (Finsupp.linearCombination ℚ fun x : DGTensorGen M B n => F x.p x.q x.hpq x.m x.b)
    (Finsupp.single ⟨p, q, h, m, b⟩ 1) = F p q h m b
  rw [Finsupp.linearCombination_single, one_smul]

lemma dgt_hom_ext {A B : ConnCDGA ℚ} {g : Hom A B} {M : DGMod A} {n : ℤ}
    {W : Type} [AddCommGroup W] [Module ℚ W] {f₁ f₂ : DGTensorSpace g M n →ₗ[ℚ] W}
    (h : ∀ p q h m b, f₁ (mkDGT g M p q n h m b) = f₂ (mkDGT g M p q n h m b)) : f₁ = f₂ := by
  ext z
  refine Submodule.Quotient.induction_on _ z fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact f₁.map_zero.trans f₂.map_zero.symm
  | add v₁ v₂ h₁ h₂ =>
    exact (f₁.map_add (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂)).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans
        (f₂.map_add (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂)).symm)
  | single x c =>
    have hs : (Submodule.Quotient.mk (p := dgTensorRel g M n) (Finsupp.single x c) :
        DGTensorSpace g M n) = c • mkDGT g M x.p x.q n x.hpq x.m x.b := by
      rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℚ) by simp,
        Submodule.Quotient.mk_smul]; rfl
    rw [hs]; exact (f₁.map_smul c _).trans
      ((congrArg (c • ·) (h x.p x.q x.hpq x.m x.b)).trans (f₂.map_smul c _).symm)

lemma dgTensorRel_le_ker_preD {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A) (n : ℤ) :
    dgTensorRel g M n ≤ LinearMap.ker (dgTensorPreD g M n) := by
  let F : ∀ (p q : ℤ) (h : p + q = n), M.deg p →ₗ[ℚ] B.deg q →ₗ[ℚ] DGTensorSpace g M (n - 1) :=
    fun p q h =>
      { toFun := fun m =>
          { toFun := fun b =>
              mkDGT g M (p - 1) q (n - 1) (by omega) (M.d p m) b +
                paritySign ℚ p • mkDGT g M p (q - 1) (n - 1) (by omega) m (B.d q b)
            map_add' := fun b₁ b₂ => by
              simp only [map_add, mkDGT_add_right, smul_add]; abel
            map_smul' := fun c b => by
              simp only [map_smul, mkDGT_smul_right, RingHom.id_apply, smul_add,
                smul_comm (paritySign ℚ p) c] }
        map_add' := fun m₁ m₂ => by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            mkDGT_add_left, smul_add]; abel
        map_smul' := fun c m => by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            mkDGT_smul_left, RingHom.id_apply, smul_add, smul_comm (paritySign ℚ p) c] }
  refine Submodule.span_le.mpr fun v hv => ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hv ⊢
  have hpre : ∀ x : DGTensorGen M B n,
      dgTensorPreD g M n (Finsupp.single x 1) = F x.p x.q x.hpq x.m x.b := by
    intro x
    refine (Finsupp.linearCombination_single (R := ℚ) ..).trans ((one_smul ℚ _).trans ?_)
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]; rfl
  rcases hv with ⟨p, q, h, m₁, m₂, b, rfl⟩ | ⟨p, q, h, c, m, b, rfl⟩ |
      ⟨p, q, h, m, b₁, b₂, rfl⟩ | ⟨p, q, h, c, m, b, rfl⟩ |
      ⟨r, p, q, h₁, h₂, a, m, b, rfl⟩
  · simp only [map_sub, hpre, map_add, LinearMap.add_apply]; abel
  · simp only [map_sub, map_smul, hpre, LinearMap.smul_apply, sub_self]
  · simp only [map_sub, hpre, map_add]; abel
  · simp only [map_sub, map_smul, hpre, sub_self]
  · simp only [map_sub, map_smul, hpre]
    dsimp only [F, LinearMap.coe_mk, AddHom.coe_mk]
    rw [M.d_smulA, B.d_mul, ← g.map_d, mkDGT_add_left, mkDGT_smul_left, mkDGT_add_right,
      mkDGT_smul_right, mkDGT_degCast_left, mkDGT_degCast_left, mkDGT_degCast_right,
      mkDGT_degCast_right]
    rw [mkDGT_smulA g M (r - 1) p q (n - 1) _ (by omega),
      mkDGT_smulA g M r (p - 1) q (n - 1) _ (by omega),
      mkDGT_smulA g M r p (q - 1) (n - 1) _ (by omega)]
    simp only [smul_add, smul_smul, koszulSign_sub_left, koszulSign_sub_right,
      koszulSign_one_left, koszulSign_one_right, paritySign_add]
    have e1 : koszulSign ℚ r p * paritySign ℚ p = koszulSign ℚ r p * paritySign ℚ p := rfl
    have e2 : paritySign ℚ r * (koszulSign ℚ r p * paritySign ℚ r) = koszulSign ℚ r p := by
      rw [mul_left_comm, paritySign_mul_self, mul_one]
    have e3 : paritySign ℚ r * paritySign ℚ p * koszulSign ℚ r p =
        koszulSign ℚ r p * (paritySign ℚ p * paritySign ℚ r) := by ring
    rw [e2, e3]
    abel

noncomputable def dgTensorD {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A) (n : ℤ) :
    DGTensorSpace g M n →ₗ[ℚ] DGTensorSpace g M (n - 1) :=
  Submodule.liftQ (dgTensorRel g M n) (dgTensorPreD g M n) (dgTensorRel_le_ker_preD g M n)

@[simp]
lemma dgTensorD_mk {A B : ConnCDGA ℚ} (g : Hom A B) (M : DGMod A)
    (p q n : ℤ) (h : p + q = n) (m : M.deg p) (b : B.deg q) :
    dgTensorD g M n (mkDGT g M p q n h m b) =
      mkDGT g M (p - 1) q (n - 1)
        ((sub_add_eq_add_sub p 1 q).trans (congrArg (· - 1) h)) (M.d p m) b +
      paritySign ℚ p • mkDGT g M p (q - 1) (n - 1)
        ((add_sub_assoc p q 1).symm.trans (congrArg (· - 1) h)) m (B.d q b) := by
  refine (Submodule.liftQ_apply (dgTensorRel g M n) (dgTensorPreD g M n) _).trans ?_
  refine (Finsupp.linearCombination_single (R := ℚ) ..).trans ((one_smul ℚ _).trans ?_)
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]; rfl

noncomputable def dgTensorActR {B : ConnCDGA ℚ} (g : Hom AEx B) (M : DGMod AEx)
    (n : ℤ) (r : R) : DGTensorSpace g M n →ₗ[ℚ] DGTensorSpace g M n :=
  liftDGT g M n
    (fun p q h =>
      { toFun := fun m =>
          { toFun := fun b => mkDGT g M p q n h m (act0 B q (g.f 0 r) b)
            map_add' := fun _ _ => by simp [mkDGT_add_right]
            map_smul' := fun _ _ => by simp [mkDGT_smul_right] }
        map_add' := fun _ _ => by ext; simp [mkDGT_add_left]
        map_smul' := fun _ _ => by ext; simp [mkDGT_smul_left] })
    fun t p q h₁ h₂ a m b => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mkDGT_smulA g M t p q n h₁ h₂, cdga_mul_act0_right]

noncomputable abbrev dgTensorChain {B : ConnCDGA ℚ} (g : Hom AEx B) (M : DGMod AEx) : RChain where
  V := DGTensorSpace g M
  d n := dgTensorD g M n
  d_sq n := fun z => LinearMap.congr_fun (dgt_hom_ext
    (f₁ := (dgTensorD g M (n - 1)).comp (dgTensorD g M n)) (f₂ := 0) fun p q h m b => by
    change dgTensorD g M (n - 1) (dgTensorD g M n (mkDGT g M p q n h m b)) = 0
    rw [dgTensorD_mk, map_add, map_smul, dgTensorD_mk, dgTensorD_mk]
    simp only [
      M.d_sq, B.d_sq, mkDGT_zero_left, mkDGT_zero_right, smul_zero, zero_add, add_zero,
      paritySign_sub, paritySign_one, mul_neg, mul_one, neg_smul, neg_add_cancel]) z
  act n :=
    { toFun := dgTensorActR g M n
      map_one' := dgt_hom_ext (f₁ := dgTensorActR g M n 1) (f₂ := 1) fun p q h m b => by
        simp only [dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
        change mkDGT g M p q n h m (act0 B q (g.f 0 AEx.one) b) = _
        rw [g.map_one, cdga_act0_one]
      map_mul' := fun r s => dgt_hom_ext
          (f₁ := dgTensorActR g M n (r * s))
          (f₂ := (dgTensorActR g M n r).comp (dgTensorActR g M n s)) fun p q h m b => by
        simp only [dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
        have hgm := g.map_mul 0 0 r s
        change mkDGT g M p q n h m (act0 B q (g.f (0 + 0) (AEx.mul 0 0 r s)) b) = _
        rw [hgm]; exact congrArg (mkDGT g M p q n h m) (cdga_act0_mul B q (g.f 0 r) (g.f 0 s) b)
      map_zero' := dgt_hom_ext (f₁ := dgTensorActR g M n 0) (f₂ := 0) fun p q h m b => by
        simp only [dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        have hg0 : g.f 0 (0 : R) = 0 := (g.f 0).map_zero
        rw [hg0, (act0 B q).map_zero, LinearMap.zero_apply, mkDGT_zero_right]
      map_add' := fun r s => dgt_hom_ext
          (f₁ := dgTensorActR g M n (r + s))
          (f₂ := dgTensorActR g M n r + dgTensorActR g M n s) fun p q h m b => by
        simp only [dgTensorActR, LinearMap.add_apply, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have hga : g.f 0 (r + s) = g.f 0 r + g.f 0 s := (g.f 0).map_add r s
        rw [hga, (act0 B q).map_add, LinearMap.add_apply, mkDGT_add_right] }
  d_act n r := fun z => LinearMap.congr_fun (dgt_hom_ext
    (f₁ := (dgTensorD g M n).comp (dgTensorActR g M n r))
    (f₂ := (dgTensorActR g M (n - 1) r).comp (dgTensorD g M n)) fun p q h m b => by
    simp only [LinearMap.comp_apply, dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk,
      dgTensorD_mk, map_add, map_smul, cdga_d_act0]) z

noncomputable def dgTensorMapFun {B : ConnCDGA ℚ} (g : Hom AEx B) {M₁ M₂ : DGMod AEx}
    (φ : DGModHom M₁ M₂) (n : ℤ) : DGTensorSpace g M₁ n →ₗ[ℚ] DGTensorSpace g M₂ n :=
  liftDGT g M₁ n
    (fun p q h =>
      { toFun := fun m =>
          { toFun := fun b => mkDGT g M₂ p q n h (φ.f p m) b
            map_add' := fun _ _ => mkDGT_add_right _ _ _ _ _ _ _ _ _
            map_smul' := fun _ _ => mkDGT_smul_right _ _ _ _ _ _ _ _ _ }
        map_add' := fun _ _ => by ext; simp [mkDGT_add_left]
        map_smul' := fun _ _ => by ext; simp [mkDGT_smul_left] })
    fun r p q h₁ h₂ a m b => by
      simp [φ.map_smulA, mkDGT_smulA g M₂ r p q n h₁ h₂]

@[simp] lemma dgTensorMapFun_mk {B : ConnCDGA ℚ} (g : Hom AEx B) {M₁ M₂ : DGMod AEx}
    (φ : DGModHom M₁ M₂) (p q n : ℤ) (h : p + q = n) (m : M₁.deg p) (b : B.deg q) :
    dgTensorMapFun g φ n (mkDGT g M₁ p q n h m b) = mkDGT g M₂ p q n h (φ.f p m) b :=
  liftDGT_mk g M₁ n _ _ p q h m b

noncomputable def dgTensorMap {B : ConnCDGA ℚ} (g : Hom AEx B) {M₁ M₂ : DGMod AEx}
    (φ : DGModHom M₁ M₂) : RChainMap (dgTensorChain g M₁) (dgTensorChain g M₂) where
  f := dgTensorMapFun g φ
  map_d n := fun z => LinearMap.congr_fun (dgt_hom_ext
    (f₁ := (dgTensorMapFun g φ (n - 1)).comp (dgTensorD g M₁ n))
    (f₂ := (dgTensorD g M₂ n).comp (dgTensorMapFun g φ n)) fun p q h m b => by
    simp only [LinearMap.comp_apply, dgTensorD_mk, map_add, map_smul, dgTensorMapFun_mk, φ.map_d]) z
  map_act n r := fun z => LinearMap.congr_fun (dgt_hom_ext
    (f₁ := (dgTensorMapFun g φ n).comp (dgTensorActR g M₁ n r))
    (f₂ := (dgTensorActR g M₂ n r).comp (dgTensorMapFun g φ n)) fun p q h m b => by
    simp only [LinearMap.comp_apply, dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk,
      dgTensorMapFun_mk]) z

noncomputable def dgTensorConeTo {B : ConnCDGA ℚ} (g : Hom AEx B)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) (n : ℤ) :
    DGTensorSpace g (coneDGMod φ) n →ₗ[ℚ] DGTensorSpace g M₁ (n - 1) × DGTensorSpace g M₂ n :=
  let C := coneDGMod φ
  liftDGT g C n
      (fun p q h =>
        { toFun := fun (m : M₁.deg (p - 1) × M₂.deg p) =>
            { toFun := fun b =>
                (mkDGT g M₁ (p - 1) q (n - 1) (by omega) m.1 b,
                  mkDGT g M₂ p q n h m.2 b)
              map_add' := fun _ _ => Prod.ext
                (mkDGT_add_right _ _ _ _ _ _ _ _ _) (mkDGT_add_right _ _ _ _ _ _ _ _ _)
              map_smul' := fun _ _ => Prod.ext
                (mkDGT_smul_right _ _ _ _ _ _ _ _ _) (mkDGT_smul_right _ _ _ _ _ _ _ _ _) }
          map_add' := fun (m₁ m₂ : M₁.deg (p - 1) × M₂.deg p) => LinearMap.ext fun b =>
            Prod.ext (mkDGT_add_left _ _ _ _ _ _ m₁.1 m₂.1 b)
              (mkDGT_add_left _ _ _ _ _ _ m₁.2 m₂.2 b)
          map_smul' := fun c (m : M₁.deg (p - 1) × M₂.deg p) => LinearMap.ext fun b =>
            Prod.ext (mkDGT_smul_left _ _ _ _ _ _ c m.1 b)
              (mkDGT_smul_left _ _ _ _ _ _ c m.2 b) })
      fun r p q h₁ h₂ a (m : M₁.deg (p - 1) × M₂.deg p) b => by
        refine Prod.ext ?_ (mkDGT_smulA g M₂ r p q n h₁ h₂ a m.2 b)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change mkDGT g M₁ (r + p - 1) q (n - 1) _
            (paritySign ℚ r •
              degCast ℚ M₁.deg (add_sub_assoc r p 1).symm (M₁.smulA r (p - 1) a m.1)) b = _
        rw [mkDGT_smul_left, mkDGT_degCast_left,
          mkDGT_smulA g M₁ r (p - 1) q (n - 1) (by omega) (by omega), smul_smul,
          koszulSign_sub_right, koszulSign_one_right, mul_comm (koszulSign ℚ r p), ← mul_assoc,
          paritySign_mul_self, one_mul]; rfl

@[simp] lemma dgTensorConeTo_mk {B : ConnCDGA ℚ} (g : Hom AEx B)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) (p q n : ℤ) (h : p + q = n)
    (m : M₁.deg (p - 1) × M₂.deg p) (b : B.deg q) :
    dgTensorConeTo g φ n (mkDGT g (coneDGMod φ) p q n h m b) =
      (mkDGT g M₁ (p - 1) q (n - 1) (by omega) m.1 b, mkDGT g M₂ p q n h m.2 b) := by
  unfold dgTensorConeTo; exact liftDGT_mk g (coneDGMod φ) n _ _ p q h m b

noncomputable def dgTensorConeEquiv {B : ConnCDGA ℚ} (g : Hom AEx B)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) (n : ℤ) :
    (dgTensorChain g (coneDGMod φ)).V n ≃ₗ[ℚ] (mappingCone (dgTensorMap g φ)).V n :=
  let C := coneDGMod φ
  let toM := dgTensorConeTo g φ n
  let fromL : DGTensorSpace g M₁ (n - 1) →ₗ[ℚ] DGTensorSpace g C n :=
    liftDGT g M₁ (n - 1)
      (fun p q h =>
        { toFun := fun m =>
            { toFun := fun b =>
                mkDGT g C (p + 1) q n (by omega)
                  (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m, (0 : M₂.deg (p + 1))) b
              map_add' := fun _ _ => mkDGT_add_right _ _ _ _ _ _ _ _ _
              map_smul' := fun _ _ => mkDGT_smul_right _ _ _ _ _ _ _ _ _ }
          map_add' := fun m₁ m₂ => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [map_add, show ((degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m₁ +
                  degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m₂, (0 : M₂.deg (p + 1))) :
                C.deg (p + 1)) =
              (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m₁, 0) +
                (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m₂, 0) from
              Prod.ext rfl (add_zero 0).symm, mkDGT_add_left]
          map_smul' := fun c m => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [map_smul, show ((c • degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m,
                  (0 : M₂.deg (p + 1))) : C.deg (p + 1)) =
              c • (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m, (0 : M₂.deg (p + 1))) from
              Prod.ext rfl (smul_zero c).symm, mkDGT_smul_left] })
      fun r p q h₁ h₂ a m b => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsm : C.smulA r (p + 1) a
            (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m, (0 : M₂.deg (p + 1))) =
            paritySign ℚ r • degCast ℚ C.deg (add_assoc r p 1)
              (degCast ℚ M₁.deg (add_sub_cancel_right (r + p) 1).symm (M₁.smulA r p a m),
                (0 : M₂.deg (r + p + 1))) := by
          have hp : ∀ {u v : ℤ} (huv : u = v) (x : M₁.deg (u - 1)),
              degCast ℚ C.deg huv (x, (0 : M₂.deg u)) =
                (degCast ℚ M₁.deg (congrArg (· - 1) huv) x, 0) := by
            intro u v huv x; cases huv; rfl
          have hs : ∀ {u v : ℤ} (huv : u = v) (x : M₁.deg u),
              M₁.smulA r v a (degCast ℚ M₁.deg huv x) =
                degCast ℚ M₁.deg (congrArg (r + ·) huv) (M₁.smulA r u a x) := by
            intro u v huv x; cases huv; rfl
          rw [hp]
          refine Prod.ext ?_ ((map_zero _).trans (smul_zero _).symm)
          change paritySign ℚ r • degCast ℚ M₁.deg _ (M₁.smulA r (p + 1 - 1) a
              (degCast ℚ M₁.deg _ m)) =
            paritySign ℚ r • degCast ℚ M₁.deg _ (degCast ℚ M₁.deg _ (M₁.smulA r p a m))
          rw [hs, degCast_trans, degCast_trans]
        have := congrArg (paritySign ℚ r • ·)
          (mkDGT_smulA g C r (p + 1) q n (by omega) (by omega) a
            (degCast ℚ M₁.deg (add_sub_cancel_right p 1).symm m, (0 : M₂.deg (p + 1))) b)
        rw [hsm, mkDGT_smul_left, paritySign_smul_self, mkDGT_degCast_left] at this
        rw [this, smul_smul, koszulSign_add_right, koszulSign_one_right, mul_left_comm,
          paritySign_mul_self, mul_one]
  let fromR : DGTensorSpace g M₂ n →ₗ[ℚ] DGTensorSpace g C n :=
    liftDGT g M₂ n
      (fun p q h =>
        { toFun := fun m =>
            { toFun := fun b => mkDGT g C p q n h ((0 : M₁.deg (p - 1)), m) b
              map_add' := fun _ _ => mkDGT_add_right _ _ _ _ _ _ _ _ _
              map_smul' := fun _ _ => mkDGT_smul_right _ _ _ _ _ _ _ _ _ }
          map_add' := fun m₁ m₂ => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [show ((0 : M₁.deg (p - 1)), m₁ + m₂) =
              ((0 : M₁.deg (p - 1)), m₁) + (0, m₂) from Prod.ext (add_zero 0).symm rfl,
              mkDGT_add_left]
          map_smul' := fun c m => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [show ((0 : M₁.deg (p - 1)), c • m) =
              c • ((0 : M₁.deg (p - 1)), m) from Prod.ext (smul_zero c).symm rfl,
              mkDGT_smul_left] })
      fun r p q h₁ h₂ a m b => by
        have hsm : C.smulA r p a ((0 : M₁.deg (p - 1)), m) =
            ((0 : M₁.deg (r + p - 1)), M₂.smulA r p a m) :=
          Prod.ext (by
            change paritySign ℚ r • degCast ℚ M₁.deg _ (M₁.smulA r (p - 1) a 0) = 0
            rw [map_zero, map_zero, smul_zero]) rfl
        simpa [hsm] using mkDGT_smulA g C r p q n h₁ h₂ a ((0 : M₁.deg (p - 1)), m) b
  let fromM := fromL.coprod fromR
  LinearEquiv.ofLinearMap toM fromM
    (LinearMap.ext fun p => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fromM, LinearMap.coprod_apply, map_add]
      have h1 : toM (fromL p.1) = (p.1, 0) :=
        Prod.ext
          (LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (LinearMap.fst ℚ _ _).comp (toM.comp fromL)) (f₂ := LinearMap.id)
            fun a b h m y => by simp [toM, fromL, C, mkDGT_degCast_left]) p.1)
          (LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (LinearMap.snd ℚ _ _).comp (toM.comp fromL)) (f₂ := 0)
            fun a b h m y => by simp [toM, fromL, C, mkDGT_zero_left]) p.1)
      have h2 : toM (fromR p.2) = (0, p.2) :=
        Prod.ext
          (LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (LinearMap.fst ℚ _ _).comp (toM.comp fromR)) (f₂ := 0)
            fun a b h m y => by simp [toM, fromR, C, mkDGT_zero_left]) p.2)
          (LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (LinearMap.snd ℚ _ _).comp (toM.comp fromR)) (f₂ := LinearMap.id)
            fun a b h m y => by simp [toM, fromR, C]) p.2)
      rw [h1, h2]; exact Prod.ext (add_zero p.1) (zero_add p.2))
    (dgt_hom_ext (f₁ := fromM.comp toM) (f₂ := LinearMap.id)
      fun p q h (m : M₁.deg (p - 1) × M₂.deg p) b => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toM, dgTensorConeTo_mk, fromM,
        LinearMap.coprod_apply, fromL, fromR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hcast : mkDGT g C (p - 1 + 1) q n (by omega)
          (degCast ℚ M₁.deg (add_sub_cancel_right (p - 1) 1).symm m.1,
            (0 : M₂.deg (p - 1 + 1))) b =
          mkDGT g C p q n h (m.1, (0 : M₂.deg p)) b := by
        have hp : degCast ℚ C.deg (sub_add_cancel p 1).symm (m.1, (0 : M₂.deg p)) =
            (degCast ℚ M₁.deg (add_sub_cancel_right (p - 1) 1).symm m.1, 0) := by
          have : ∀ {u v : ℤ} (huv : u = v) (x : M₁.deg (u - 1)),
              degCast ℚ C.deg huv (x, (0 : M₂.deg u)) =
                (degCast ℚ M₁.deg (congrArg (· - 1) huv) x, 0) := by
            intro u v huv x; cases huv; rfl
          exact this _ _
        rw [← hp, mkDGT_degCast_left]
      rw [hcast, ← mkDGT_add_left]
      exact congrArg (fun u : C.deg p => mkDGT g C p q n h u b)
        (Prod.ext (add_zero m.1) (zero_add m.2)))

noncomputable def dgTensorConeMap {B : ConnCDGA ℚ} (g : Hom AEx B)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) :
    RChainMap (dgTensorChain g (coneDGMod φ)) (mappingCone (dgTensorMap g φ)) where
  f n := dgTensorConeTo g φ n
  map_d n z := LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (dgTensorConeTo g φ (n - 1)).comp (dgTensorD g (coneDGMod φ) n))
      (f₂ := ((mappingCone (dgTensorMap g φ)).d n).comp (dgTensorConeTo g φ n))
      fun p q h (m : M₁.deg (p - 1) × M₂.deg p) b => by
      simp only [LinearMap.comp_apply]
      rw [dgTensorD_mk, map_add, map_smul, dgTensorConeTo_mk, dgTensorConeTo_mk, dgTensorConeTo_mk]
      refine Prod.ext ?_ ?_
      · change mkDGT g M₁ (p - 1 - 1) q (n - 1 - 1) _ (-M₁.d (p - 1) m.1) b +
            paritySign ℚ p • mkDGT g M₁ (p - 1) (q - 1) (n - 1 - 1) _ m.1 (B.d q b) =
          -dgTensorD g M₁ (n - 1) (mkDGT g M₁ (p - 1) q (n - 1) _ m.1 b)
        rw [dgTensorD_mk]
        have hneg : mkDGT g M₁ (p - 1 - 1) q (n - 1 - 1) (by omega) (-M₁.d (p - 1) m.1) b =
            -mkDGT g M₁ (p - 1 - 1) q (n - 1 - 1) (by omega) (M₁.d (p - 1) m.1) b := by
          simpa using mkDGT_smul_left g M₁ (p - 1 - 1) q (n - 1 - 1) (by omega) (-1)
            (M₁.d (p - 1) m.1) b
        rw [hneg, paritySign_sub, paritySign_one, mul_neg, mul_one, neg_smul, neg_add, neg_neg]
      · change mkDGT g M₂ (p - 1) q (n - 1) _ (φ.f (p - 1) m.1 + M₂.d p m.2) b +
            paritySign ℚ p • mkDGT g M₂ p (q - 1) (n - 1) _ m.2 (B.d q b) =
          dgTensorMapFun g φ (n - 1) (mkDGT g M₁ (p - 1) q (n - 1) _ m.1 b) +
            dgTensorD g M₂ n (mkDGT g M₂ p q n h m.2 b)
        rw [mkDGT_add_left, dgTensorMapFun_mk, dgTensorD_mk, add_assoc]) z
  map_act n r z := LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (dgTensorConeTo g φ n).comp (dgTensorActR g (coneDGMod φ) n r))
      (f₂ := ((mappingCone (dgTensorMap g φ)).act n r).comp (dgTensorConeTo g φ n))
      fun p q h (m : M₁.deg (p - 1) × M₂.deg p) b => by
      simp only [LinearMap.comp_apply, dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk,
        dgTensorConeTo_mk]
      symm
      exact Prod.ext
        (show dgTensorActR g M₁ (n - 1) r _ = _ from
          liftDGT_mk g M₁ (n - 1) _ _ (p - 1) q (by omega) m.1 b)
        (show dgTensorActR g M₂ n r _ = _ from
          liftDGT_mk g M₂ n _ _ p q h m.2 b)) z

lemma dgTensorConeMap_isQIso {B : ConnCDGA ℚ} (g : Hom AEx B)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) :
    (dgTensorConeMap g φ).IsQIso :=
  RChainMap.isQIso_ofEquiv (dgTensorConeEquiv g φ)
    (dgTensorConeMap g φ).map_d (dgTensorConeMap g φ).map_act

lemma kflat_preserves_qiso {B : ConnCDGA ℚ} {g : Hom AEx B} (hg : IsKFlat g)
    {M₁ M₂ : DGMod AEx} (φ : DGModHom M₁ M₂) (hφ : (dgModHomChain φ).IsQIso) :
    (dgTensorMap g φ).IsQIso := by
  have hTC : IsDGTensorAcyclic g (coneDGMod φ) :=
    hg (coneDGMod φ) ((isExact_mappingCone_iff (dgModHomChain φ)).mpr hφ)
  have hq := dgTensorConeMap_isQIso g φ
  refine (isExact_mappingCone_iff (dgTensorMap g φ)).mp fun n y hy => ?_
  obtain ⟨z, hz⟩ := (hq n).2 (Submodule.Quotient.mk ⟨y, hy⟩)
  have h0 : z = 0 := Quotient.inductionOn' z fun x => by
    have ⟨u, hu⟩ : ∃ u : DGTensorSpace g (coneDGMod φ) (n + 1),
        degCast ℚ (DGTensorSpace g (coneDGMod φ)) (add_sub_cancel_right n 1)
          (dgTensorD g (coneDGMod φ) (n + 1) u) = x.1 :=
      Submodule.Quotient.induction_on _ x.1
        (fun v (hv : dgTensorPreD g (coneDGMod φ) n v = 0) =>
          let ⟨w, hw⟩ := hTC n v hv
          ⟨Submodule.Quotient.mk w, hw.symm⟩) x.2
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, hu⟩
  have hy0 :
      (Submodule.Quotient.mk (p := (mappingCone (dgTensorMap g φ)).bdrySub n) ⟨y, hy⟩) = 0 := by
    rw [← hz, h0, map_zero]; rfl
  exact (Submodule.Quotient.mk_eq_zero _).mp hy0

noncomputable abbrev piDGMod {ι : Type} (F : ι → DGMod AEx) : DGMod AEx where
  deg n := ∀ i, (F i).deg n
  d n := { toFun := fun x i => (F i).d n (x i),
           map_add' := fun _ _ => funext fun _ => map_add _ _ _,
           map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  d_sq n x := funext fun i => (F i).d_sq n (x i)
  smulA p q :=
    { toFun := fun a =>
        { toFun := fun x i => (F i).smulA p q a (x i)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp }
  one_smulA q x := by
    have hc : ∀ {a b : ℤ} (hab : a = b) (u : ∀ i, (F i).deg a) (i : ι),
        degCast ℚ (fun n => ∀ i, (F i).deg n) hab u i = degCast ℚ (F i).deg hab (u i) := by
      intro a b hab u i; cases hab; rfl
    exact funext fun i => (hc _ _ i).trans ((F i).one_smulA q (x i))
  mul_smulA p q r a b x := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (y : ∀ i, (F i).deg u) (i : ι),
        degCast ℚ (fun n => ∀ i, (F i).deg n) huv y i = degCast ℚ (F i).deg huv (y i) := by
      intro u v huv y i; cases huv; rfl
    exact funext fun i => (hc _ _ i).trans ((F i).mul_smulA p q r a b (x i))
  d_smulA p q a x := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (y : ∀ i, (F i).deg u) (i : ι),
        degCast ℚ (fun n => ∀ i, (F i).deg n) huv y i = degCast ℚ (F i).deg huv (y i) := by
      intro u v huv y i; cases huv; rfl
    exact funext fun i => ((F i).d_smulA p q a (x i)).trans (by simp [hc])

noncomputable def dgTensorPiEquiv {B : ConnCDGA ℚ} (g : Hom AEx B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → DGMod AEx) :
    ∀ n : ℤ,
      (dgTensorChain g (piDGMod F)).V n ≃ₗ[ℚ] (piRChain fun i => dgTensorChain g (F i)).V n :=
  fun n =>
    let proj : ∀ i : ι, DGModHom (piDGMod F) (F i) := fun i =>
      ⟨fun _ => LinearMap.proj i, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    let inj : ∀ i : ι, DGModHom (F i) (piDGMod F) := fun i =>
      ⟨fun _ => LinearMap.single ℚ (fun j => (F j).deg _) i,
        fun m x => funext fun j => by
          change (Pi.single (M := fun k => (F k).deg (m - 1)) i ((F i).d m x)) j =
            (F j).d m (Pi.single (M := fun k => (F k).deg m) i x j)
          by_cases h : j = i
          · subst h; simp only [Pi.single_eq_same]
          · simp only [Pi.single_eq_of_ne h, map_zero],
        fun r q a x => funext fun j => by
          change (Pi.single (M := fun k => (F k).deg (r + q)) i ((F i).smulA r q a x)) j =
            (F j).smulA r q a (Pi.single (M := fun k => (F k).deg q) i x j)
          by_cases h : j = i
          · subst h; simp only [Pi.single_eq_same]
          · simp only [Pi.single_eq_of_ne h, map_zero]⟩
    LinearEquiv.ofLinearMap
      (LinearMap.pi fun i => (dgTensorMap g (proj i)).f n)
      (∑ i : ι, ((dgTensorMap g (inj i)).f n).comp
        ({ toFun := fun f => f i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (∀ j, DGTensorSpace g (F j) n) →ₗ[ℚ] DGTensorSpace g (F i) n))
      (LinearMap.ext fun y => funext fun i => by
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum,
          LinearMap.id_apply]
        rw [Finset.sum_eq_single i]
        · change ((dgTensorMapFun g (proj i) n).comp (dgTensorMapFun g (inj i) n)) (y i) =
            (LinearMap.id : DGTensorSpace g (F i) n →ₗ[ℚ] DGTensorSpace g (F i) n) (y i)
          exact LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (dgTensorMapFun g (proj i) n).comp (dgTensorMapFun g (inj i) n))
            (f₂ := LinearMap.id) fun p q h m b => by
            simp [proj, inj]) (y i)
        · intro j _ hji
          change ((dgTensorMapFun g (proj i) n).comp (dgTensorMapFun g (inj j) n)) (y j) =
            (0 : DGTensorSpace g (F j) n →ₗ[ℚ] DGTensorSpace g (F i) n) (y j)
          exact LinearMap.congr_fun (dgt_hom_ext
            (f₁ := (dgTensorMapFun g (proj i) n).comp (dgTensorMapFun g (inj j) n))
            (f₂ := 0) fun p q h m b => by
            simp [proj, inj, Pi.single_eq_of_ne (Ne.symm hji), mkDGT_zero_left]) (y j)
        · intro hi; exact absurd (Finset.mem_univ i) hi)
      (dgt_hom_ext
        (f₁ := (∑ i : ι, ((dgTensorMap g (inj i)).f n).comp
          ({ toFun := fun f => f i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (∀ j, DGTensorSpace g (F j) n) →ₗ[ℚ] DGTensorSpace g (F i) n)).comp
          (LinearMap.pi fun i => (dgTensorMap g (proj i)).f n))
        (f₂ := LinearMap.id) fun p q h m b => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
          LinearMap.id_apply, dgTensorMap]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.pi_apply, dgTensorMapFun_mk, proj, inj,
          LinearMap.proj_apply, LinearMap.single_apply]
        have hm : (∑ i : ι, Pi.single i (m i)) = m := by
          ext i; simp [Pi.single_apply]
        have hsum : ∀ s : Finset ι,
            ∑ i ∈ s, mkDGT g (piDGMod F) p q n h (Pi.single i (m i)) b =
              mkDGT g (piDGMod F) p q n h (∑ i ∈ s, Pi.single i (m i)) b := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mkDGT_zero_left]
          | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mkDGT_add_left, ih]
        rw [hsum, hm])

noncomputable def dgTensorPiMap {B : ConnCDGA ℚ} (g : Hom AEx B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → DGMod AEx) :
    RChainMap (dgTensorChain g (piDGMod F)) (piRChain fun i => dgTensorChain g (F i)) :=
  let proj : ∀ i, DGModHom (piDGMod F) (F i) :=
    fun i => ⟨fun n => (LinearMap.proj i : (∀ j, (F j).deg n) →ₗ[ℚ] (F i).deg n),
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  RChainMap.ofEquiv (dgTensorPiEquiv g F)
    (fun n z => funext fun i => (dgTensorMap g (proj i)).map_d n z)
    (fun n r z => funext fun i => (dgTensorMap g (proj i)).map_act n r z)

lemma dgTensorPiMap_isQIso {B : ConnCDGA ℚ} (g : Hom AEx B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → DGMod AEx) :
    (dgTensorPiMap g F).IsQIso :=
  RChainMap.isQIso_ofEquiv _ _ _

/-- Discrete dg `AEx`-module concentrated in degree `0` for any `R`-module `N`. -/
abbrev discDeg (N : Type) : ℤ → Type
  | Int.ofNat 0 => N
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc _ => PUnit

noncomputable instance instDiscGrp (N : Type) [AddCommGroup N] (n : ℤ) :
    AddCommGroup (discDeg N n) :=
  match n with
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup N)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instDiscMod (N : Type) [AddCommGroup N] [Module R N] (n : ℤ) :
    Module ℚ (discDeg N n) :=
  match n with
  | Int.ofNat 0 => Module.compHom N (algebraMap ℚ R)
  | Int.ofNat (_ + 1) => inferInstanceAs (Module ℚ PUnit)
  | Int.negSucc _ => inferInstanceAs (Module ℚ PUnit)

lemma discDeg_subsingleton {N : Type} {n : ℤ} (h : n ≠ 0) : Subsingleton (discDeg N n) := by
  match n with
  | Int.ofNat 0 => exact absurd rfl h
  | Int.ofNat (_ + 1) => exact inferInstanceAs (Subsingleton PUnit)
  | Int.negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

noncomputable def discSmulA (N : Type) [AddCommGroup N] [Module R N] (p q : ℤ) :
    AEx.deg p →ₗ[ℚ] discDeg N q →ₗ[ℚ] discDeg N (p + q) :=
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 =>
    letI : Module ℚ N := Module.compHom N (algebraMap ℚ R)
    { toFun := fun (r : R) =>
        ({ toFun := fun (x : N) => r • x
           map_add' := fun x y => smul_add r x y
           map_smul' := fun c (x : N) => by
             change r • (algebraMap ℚ R c • x) = algebraMap ℚ R c • (r • x)
             rw [← mul_smul, ← mul_smul, mul_comm] } : N →ₗ[ℚ] N)
      map_add' := fun (r₁ : R) (r₂ : R) => LinearMap.ext fun (x : N) => add_smul r₁ r₂ x
      map_smul' := fun c (r : R) => LinearMap.ext fun (x : N) => by
        change (c • r) • x = algebraMap ℚ R c • (r • x)
        rw [Algebra.smul_def, mul_smul] }
  | Int.ofNat 0, Int.ofNat (_ + 1) => 0
  | Int.ofNat 0, Int.negSucc _ => 0
  | Int.ofNat (_ + 1), _ => 0
  | Int.negSucc _, _ => 0

noncomputable abbrev discMod (N : Type) [AddCommGroup N] [Module R N] : DGMod AEx where
  deg := discDeg N
  d _ := 0
  d_sq _ _ := rfl
  smulA := discSmulA N
  one_smulA q x := by
    match q with
    | Int.ofNat 0 => exact one_smul R (show N from x)
    | Int.ofNat (_ + 1) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  mul_smulA p q r a b x := by
    by_cases h0 : p + q + r = 0
    · by_cases hr : r = 0
      · subst hr
        by_cases hp : p = 0
        · have hq : q = 0 := by omega
          subst hp; subst hq
          exact mul_smul (show R from a) (show R from b) (show N from x)
        · by_cases hq : q = 0
          · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
          · have hb0 : discSmulA N q 0 b x = 0 := by
              match q with
              | Int.ofNat 0 => exact absurd rfl hq
              | Int.ofNat (_ + 1) => rfl
              | Int.negSucc _ => rfl
            have hab0 : aexMul p q a b = 0 := by
              match p, q with
              | Int.ofNat 0, _ => exact absurd rfl hp
              | _, Int.ofNat 0 => exact absurd rfl hq
              | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
              | Int.ofNat 1, Int.negSucc _ => rfl
              | Int.ofNat (_ + 2), _ => rfl
              | Int.negSucc _, _ => rfl
            have h1 : discSmulA N (p + q) 0 (AEx.mul p q a b) = 0 := by
              rw [show AEx.mul p q a b = aexMul p q a b from rfl, hab0]; exact map_zero _
            have h2 : discSmulA N q 0 b x = 0 := hb0
            rw [h1, h2]; simp
      · have hx : x = 0 := @Subsingleton.elim _ (discDeg_subsingleton hr) _ _
        simp [hx]
    · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
  d_smulA p q a x := by rw [show AEx.d p a = 0 from rfl, (discSmulA N (p - 1) q).map_zero]; simp

/-- Free polynomial dg `AEx`-module `AEx[t]` and its Koszul localization cone for `s : R`. -/
noncomputable abbrev polyAExMod : DGMod AEx where
  deg n := ℕ →₀ AEx.deg n
  d n := Finsupp.mapRange.linearMap (AEx.d n)
  d_sq n P := by ext j; simp [AEx.d_sq]
  smulA p q :=
    { toFun := fun a => Finsupp.mapRange.linearMap (AEx.mul p q a)
      map_add' := fun a₁ a₂ => by ext j x; simp
      map_smul' := fun c a => by ext j x; simp }
  one_smulA q P := by
    have hc : ∀ {a b : ℤ} (hab : a = b) (U : ℕ →₀ AEx.deg a) (j : ℕ),
        degCast ℚ (fun n => ℕ →₀ AEx.deg n) hab U j = degCast ℚ AEx.deg hab (U j) := by
      intro a b hab U j; cases hab; rfl
    ext j; rw [hc]; exact AEx.one_mul q (P j)
  mul_smulA p q r a b P := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (U : ℕ →₀ AEx.deg u) (j : ℕ),
        degCast ℚ (fun n => ℕ →₀ AEx.deg n) huv U j = degCast ℚ AEx.deg huv (U j) := by
      intro u v huv U j; cases huv; rfl
    ext j; rw [hc]; exact AEx.mul_assoc p q r a b (P j)
  d_smulA p q a P := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (U : ℕ →₀ AEx.deg u) (j : ℕ),
        degCast ℚ (fun n => ℕ →₀ AEx.deg n) huv U j = degCast ℚ AEx.deg huv (U j) := by
      intro u v huv U j; cases huv; rfl
    ext j; simp [hc, AEx.d_mul]

noncomputable def polyAExLocEndo (s : R) : DGModHom polyAExMod polyAExMod where
  f n := Finsupp.lsum ℚ fun j =>
    (Finsupp.lsingle (j + 1)).comp (act0 AEx n s) - Finsupp.lsingle j
  map_d n (P : ℕ →₀ AEx.deg n) := by
    let f0 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (act0 AEx n s) - Finsupp.lsingle j)
    let f1 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (act0 AEx (n - 1) s) - Finsupp.lsingle j)
    change f1 (Finsupp.mapRange.linearMap (AEx.d n) P) = Finsupp.mapRange.linearMap (AEx.d n) (f0 P)
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single j x =>
      simp only [f0, f1, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply, map_sub]
      rw [cdga_d_act0 AEx n s x]
  map_smulA p q a (P : ℕ →₀ AEx.deg q) := by
    let f0 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (act0 AEx q s) - Finsupp.lsingle j)
    let f1 := Finsupp.lsum ℚ (fun j : ℕ =>
      (Finsupp.lsingle (j + 1)).comp (act0 AEx (p + q) s) - Finsupp.lsingle j)
    change f1 (Finsupp.mapRange.linearMap (AEx.mul p q a) P) =
      Finsupp.mapRange.linearMap (AEx.mul p q a) (f0 P)
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single j x =>
      simp only [f0, f1, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply, map_sub]
      rw [cdga_mul_act0_right AEx p q s a x]

noncomputable abbrev koszulMod (s : R) : DGMod AEx := coneDGMod (polyAExLocEndo s)

noncomputable def koszulAugFun (s : R) (n : ℤ) :
    (koszulMod s).deg n →ₗ[ℚ] (discMod (Localization.Away s)).deg n :=
  match n with
  | Int.ofNat 0 =>
    letI : Module ℚ (Localization.Away s) :=
      Module.compHom (Localization.Away s) (algebraMap ℚ R)
    { toFun := fun (p : (ℕ →₀ AEx.deg (0 - 1)) × (ℕ →₀ R)) =>
        Polynomial.eval₂ (algebraMap R (Localization.Away s))
          (IsLocalization.Away.invSelf s) (toPoly (T := R) p.2)
      map_add' := fun p₁ p₂ => by
        change Polynomial.eval₂ _ _ (toPoly (T := R) (p₁.2 + p₂.2)) = _
        exact (congrArg _ (toPoly_add (T := R) p₁.2 p₂.2)).trans (Polynomial.eval₂_add _ _)
      map_smul' := fun c (p : (ℕ →₀ AEx.deg (0 - 1)) × (ℕ →₀ R)) => by
        have hc : toPoly (T := R) (c • p.2) =
            Polynomial.C (algebraMap ℚ R c) * toPoly (T := R) p.2 := by
          ext j; simp [Algebra.smul_def]
        change Polynomial.eval₂ (algebraMap R (Localization.Away s))
            (IsLocalization.Away.invSelf s) (toPoly (T := R) (c • p.2)) =
          algebraMap ℚ R c • Polynomial.eval₂ (algebraMap R (Localization.Away s))
            (IsLocalization.Away.invSelf s) (toPoly (T := R) p.2)
        rw [hc, Polynomial.eval₂_mul, Polynomial.eval₂_C, Algebra.smul_def] }
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

noncomputable def koszulAug (s : R) :
    DGModHom (koszulMod s) (discMod (Localization.Away s)) where
  f := koszulAugFun s
  map_d n p := by
    by_cases hn1 : n = 1
    · subst hn1
      let p1 : ℕ →₀ R := p.1
      let u0p : ℕ →₀ R := (polyAExLocEndo s).f 0 p1
      let d1p : ℕ →₀ R := polyAExMod.d 1 p.2
      have hd1 : d1p = 0 := by ext j; rfl
      change Polynomial.eval₂ (algebraMap R (Localization.Away s))
        (IsLocalization.Away.invSelf s) (toPoly (T := R) (u0p + d1p)) = 0
      rw [hd1, add_zero]
      let f0 : (ℕ →₀ R) →ₗ[ℚ] (ℕ →₀ R) := (polyAExLocEndo s).f 0
      change Polynomial.eval₂ (algebraMap R (Localization.Away s))
        (IsLocalization.Away.invSelf s) (toPoly (T := R) (f0 p1)) = 0
      induction p1 using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, toPoly_zero (T := R), Polynomial.eval₂_zero]
      | add P₁ P₂ h₁ h₂ =>
        rw [map_add, toPoly_add (T := R), Polynomial.eval₂_add, h₁, h₂, add_zero]
      | single j r =>
        have hs : f0 (Finsupp.single j r) =
            Finsupp.single (j + 1) (s * r) - Finsupp.single j r := by
          let step : ℕ → R →ₗ[ℚ] (ℕ →₀ R) := fun k =>
            (Finsupp.lsingle (k + 1)).comp (act0 AEx 0 s) - Finsupp.lsingle k
          change (Finsupp.single j r).sum (fun k x => step k x) = _
          refine (@Finsupp.sum_single_index ℕ R (ℕ →₀ R) _ _ j r
            (fun k x => step k x) (map_zero (step j))).trans ?_
          simp only [step, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
          exact congrArg (fun z : R => Finsupp.single (j + 1) z - Finsupp.single j r)
            (degCast_self_cdga AEx (zero_add 0) (s * r))
        rw [hs, toPoly_sub (T := R), toPoly_single (T := R), toPoly_single (T := R),
          Polynomial.eval₂_sub, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
          map_mul, pow_succ', ← mul_assoc, mul_right_comm (algebraMap R _ s),
          IsLocalization.Away.mul_invSelf, one_mul, sub_self]
    · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
  map_smulA p q a x := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq
        let a0 : R := a
        let x2 : ℕ →₀ R := x.2
        have hsm : ((koszulMod s).smulA 0 0 a x).2 =
            Finsupp.mapRange (fun r : R => a0 * r) (mul_zero a0) x2 := rfl
        change Polynomial.eval₂ (algebraMap R (Localization.Away s))
            (IsLocalization.Away.invSelf s) (toPoly (T := R) ((koszulMod s).smulA 0 0 a x).2) =
          a0 • Polynomial.eval₂ (algebraMap R (Localization.Away s))
            (IsLocalization.Away.invSelf s) (toPoly (T := R) x2)
        rw [hsm]
        have hm : toPoly (T := R) (Finsupp.mapRange (fun r : R => a0 * r) (mul_zero a0) x2) =
            Polynomial.C a0 * toPoly (T := R) x2 := by
          ext j; simp
        rw [hm, Polynomial.eval₂_mul, Polynomial.eval₂_C, Algebra.smul_def]
      · by_cases hp1 : p = 1
        · have hq : q = -1 := by omega
          subst hp1; subst hq
          have hx : x = 0 := by
            haveI : Subsingleton (AEx.deg (-1 - 1)) := aex_subsingleton (by omega) (by omega)
            haveI : Subsingleton (AEx.deg (-1)) := aex_subsingleton (by omega) (by omega)
            exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          rw [hx, map_zero, map_zero]; exact (map_zero _).symm
        · have ha : a = 0 := @Subsingleton.elim _ (aex_subsingleton hp hp1) _ _
          rw [ha, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · exact @Subsingleton.elim _ (discDeg_subsingleton h0) _ _

lemma koszulAug_isQIso (s : R) (hsev : ev0 s = 0) :
    (dgModHomChain (koszulAug s)).IsQIso := by
  have htoPoly : ∀ P : ℕ →₀ R,
      toPoly (T := R) ((polyAExLocEndo s).f 0 P) =
        (Polynomial.C s * Polynomial.X - 1) * toPoly (T := R) P := by
    let g0 : (ℕ →₀ R) →ₗ[ℚ] (ℕ →₀ R) := (polyAExLocEndo s).f 0
    intro P; change toPoly (T := R) (g0 P) = (Polynomial.C s * Polynomial.X - 1) * toPoly (T := R) P
    induction P using Finsupp.induction_linear with
    | zero => rw [map_zero, toPoly_zero, mul_zero]
    | add P₁ P₂ h₁ h₂ => rw [map_add, toPoly_add, h₁, h₂, toPoly_add, mul_add]
    | single j a =>
      have hs : g0 (Finsupp.single j a) = Finsupp.single (j + 1) (s * a) - Finsupp.single j a := by
        let step : ℕ → R →ₗ[ℚ] (ℕ →₀ R) := fun k =>
          (Finsupp.lsingle (k + 1)).comp (act0 AEx 0 s) - Finsupp.lsingle k
        change (Finsupp.single j a).sum (fun k x => step k x) = _
        refine (@Finsupp.sum_single_index ℕ R (ℕ →₀ R) _ _ j a
          (fun k x => step k x) (map_zero (step j))).trans ?_
        simp only [step, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
        exact congrArg (fun z : R => Finsupp.single (j + 1) z - Finsupp.single j a)
          (degCast_self_cdga AEx (zero_add 0) (s * a))
      rw [hs, toPoly_sub, toPoly_single, toPoly_single, sub_mul, one_mul, mul_assoc,
        Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]
  have hloc1 : ∀ W : ℕ →₀ ℚ, ((polyAExLocEndo s).f 1 W : ℕ →₀ ℚ) = -W := by
    let g1 : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := (polyAExLocEndo s).f 1
    intro W; change g1 W = -W
    induction W using Finsupp.induction_linear with
    | zero => rw [map_zero, neg_zero]
    | add W₁ W₂ h₁ h₂ => rw [map_add, h₁, h₂, neg_add]
    | single j c =>
      let f1 : ℚ →ₗ[ℚ] ℚ := act0 AEx 1 s
      have hfc : f1 c = 0 := by change ev0 s * c = 0; simp [hsev]
      let step : ℕ → ℚ →ₗ[ℚ] (ℕ →₀ ℚ) := fun k =>
        (Finsupp.lsingle (k + 1)).comp f1 - Finsupp.lsingle k
      have hsc : step j c = Finsupp.single (j + 1) (f1 c) - Finsupp.single j c := rfl
      change (Finsupp.single j c).sum (fun k x => step k x) = _
      refine (@Finsupp.sum_single_index ℕ ℚ (ℕ →₀ ℚ) _ _ j c
        (fun k x => step k x) (map_zero (step j))).trans ?_
      rw [hsc, hfc, Finsupp.single_zero, zero_sub]
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    have hsub1 : Subsingleton (ℕ →₀ AEx.deg (0 - 1)) := by
      haveI : Subsingleton (AEx.deg (0 - 1)) := aex_subsingleton (n := 0 - 1) (by omega) (by omega)
      exact inferInstance
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      rw [← sub_eq_zero, ← map_sub] at h
      rw [← sub_eq_zero]
      obtain ⟨x, hx⟩ : ∃ x : LinearMap.ker ((koszulMod s).d 0),
          Submodule.Quotient.mk (p := (dgModChain (koszulMod s)).bdrySub 0) x = q₁ - q₂ :=
        Quotient.inductionOn' (q₁ - q₂) fun x => ⟨x, rfl⟩
      rw [← hx] at h ⊢
      have hev0 : Polynomial.eval₂ (algebraMap R (Localization.Away s))
          (IsLocalization.Away.invSelf s) (toPoly (T := R) x.1.2) = 0 := by
        rcases (Submodule.Quotient.mk_eq_zero _).mp h with ⟨w, hw⟩
        exact hw.symm
      set P : Polynomial R := toPoly (T := R) x.1.2
      let N := P.natDegree
      have hsumL : algebraMap R (Localization.Away s)
          (∑ j ∈ Finset.range (N + 1), P.coeff j * s ^ (N - j)) = 0 := by
        have h0 : algebraMap R (Localization.Away s) s ^ N *
            Polynomial.eval₂ (algebraMap R (Localization.Away s))
              (IsLocalization.Away.invSelf s) P = 0 := by rw [hev0, mul_zero]
        rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self N) _, Finset.mul_sum] at h0
        rw [map_sum, ← h0]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [map_mul, map_pow, mul_left_comm]
        conv_rhs => rw [← Nat.sub_add_cancel hjN, pow_add, mul_assoc, ← mul_pow,
          IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s)
        (Localization.Away s) _).mp hsumL
      dsimp only at hM
      have hdvd : Polynomial.C s * Polynomial.X - 1 ∣ P := by
        refine poly_CtX_sub_one_dvd s P (N + M) (Nat.le_add_right N M) ?_
        have hsp : ∑ j ∈ Finset.range (N + M + 1), P.coeff j * s ^ (N + M - j) =
            ∑ j ∈ Finset.range (N + 1), P.coeff j * s ^ (N + M - j) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
          have hgt : N < j := by simp only [Finset.mem_range, not_lt] at hj; exact hj
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        rw [hsp, show ∑ j ∈ Finset.range (N + 1), P.coeff j * s ^ (N + M - j) =
            s ^ M * ∑ j ∈ Finset.range (N + 1), P.coeff j * s ^ (N - j) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← mul_assoc, mul_comm (s ^ M), mul_assoc, ← pow_add,
            show M + (N - j) = N + M - j by omega], hM]
      rcases hdvd with ⟨Q, hQ⟩
      let fQ : ℕ →₀ R := fromPoly (T := R) Q
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(fQ, (0 : polyAExMod.deg 1)), ?_⟩
      refine Prod.ext (@Subsingleton.elim _ hsub1 _ _) ?_
      let uQ : ℕ →₀ R := (polyAExLocEndo s).f 0 fQ
      let x2 : ℕ →₀ R := x.1.2
      let d10 : ℕ →₀ R := polyAExMod.d 1 0
      have hd10 : d10 = 0 := by ext j; rfl
      change uQ + d10 = x2
      rw [hd10, add_zero]
      apply toPoly_injective (T := R)
      rw [htoPoly, toPoly_fromPoly]
      exact hQ.symm
    · intro q
      refine Quotient.inductionOn' q fun z => ?_
      obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers s) z.1
      dsimp only at hr
      let P : ℕ →₀ R := Finsupp.single m r
      have hcycP : (koszulMod s).d 0 (0, P) = 0 :=
        Prod.ext (by change -polyAExMod.d (0 - 1) 0 = 0; rw [map_zero, neg_zero])
          (@Subsingleton.elim _ hsub1 _ _)
      refine ⟨Submodule.Quotient.mk ⟨(0, P), hcycP⟩, ?_⟩
      apply congrArg (Submodule.Quotient.mk (p := (dgModChain _).bdrySub 0))
      ext
      have hu : IsUnit (algebraMap R (Localization.Away s) (s ^ m)) :=
        IsLocalization.map_units _ ⟨s ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers s) m⟩
      refine hu.mul_right_cancel ?_
      rw [hr]
      change Polynomial.eval₂ (algebraMap R (Localization.Away s))
          (IsLocalization.Away.invSelf s) (Polynomial.monomial m r) *
        algebraMap R (Localization.Away s) (s ^ m) = algebraMap R (Localization.Away s) r
      rw [Polynomial.eval₂_monomial, map_pow, mul_assoc, ← mul_pow, mul_comm _ (algebraMap R _ s),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  · have hsubD : Subsingleton ((dgModChain (discMod (Localization.Away s))).H n) := by
      haveI : Subsingleton (discDeg (Localization.Away s) n) := discDeg_subsingleton hn0
      exact ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
        congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim x.1 y.1))⟩
    suffices hex : ∀ x : (koszulMod s).deg n, (koszulMod s).d n x = 0 →
        ∃ y : (koszulMod s).deg (n + 1), (dgModChain (koszulMod s)).bdry n y = x by
      haveI : Subsingleton ((dgModChain (koszulMod s)).H n) := by
        refine ⟨fun a b => ?_⟩
        rw [← sub_eq_zero]
        refine Quotient.inductionOn' (a - b) fun x =>
          (Submodule.Quotient.mk_eq_zero _).mpr (hex x.1 x.2)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    intro x hx
    by_cases hn1 : n = 1
    · subst hn1
      let x1 : ℕ →₀ R := x.1
      let x2 : ℕ →₀ ℚ := x.2
      have hx1 : x1 = 0 := by
        let ux : ℕ →₀ R := (polyAExLocEndo s).f 0 x1
        have hu : ux = 0 := by
          have h2 := congrArg Prod.snd hx
          let d1x : ℕ →₀ R := polyAExMod.d 1 x2
          have hd0 : d1x = 0 := by ext j; rfl
          change ux + d1x = 0 at h2
          rw [hd0, add_zero] at h2; exact h2
        have hpoly : (Polynomial.C s * Polynomial.X - 1) * toPoly (T := R) x1 = 0 := by
          rw [← htoPoly x1]
          exact (congrArg (toPoly (T := R)) hu).trans (toPoly_zero (T := R))
        exact toPoly_injective (T := R)
          (poly_CtX_sub_one_mul_injective (T := R) s (hpoly.trans (mul_zero _).symm))
      refine ⟨(-x2, (0 : polyAExMod.deg 2)), Prod.ext ?_ ?_⟩
      · change (-polyAExMod.d 1 (-x2) : ℕ →₀ R) = x1
        rw [hx1]; ext j; rfl
      · let u2 : ℕ →₀ ℚ := (polyAExLocEndo s).f 1 (-x2)
        let d20 : ℕ →₀ ℚ := polyAExMod.d 2 0
        have hd20 : d20 = 0 := by ext j; rfl
        change u2 + d20 = x2
        rw [hd20, add_zero]; exact (hloc1 (-x2)).trans (neg_neg x2)
    · by_cases hn2 : n = 2
      · subst hn2
        have hx1 : (x.1 : ℕ →₀ ℚ) = 0 := by
          let x1 : ℕ →₀ ℚ := x.1
          let u1 : ℕ →₀ ℚ := (polyAExLocEndo s).f 1 x1
          let d2x : ℕ →₀ ℚ := polyAExMod.d 2 x.2
          have hd2x : d2x = 0 := by ext j; rfl
          have h2 := congrArg Prod.snd hx
          change u1 + d2x = 0 at h2
          rw [hd2x, add_zero] at h2
          exact neg_eq_zero.mp ((hloc1 x1).symm.trans h2)
        have hx2 : x.2 = 0 := by
          haveI : Subsingleton (AEx.deg 2) := aex_subsingleton (by omega) (by omega)
          exact Subsingleton.elim _ _
        exact ⟨0, by rw [map_zero]; exact Prod.ext hx1.symm hx2.symm⟩
      · have hx1 : x.1 = 0 := by
          haveI : Subsingleton (AEx.deg (n - 1)) := aex_subsingleton (by omega) (by omega)
          exact Subsingleton.elim _ _
        have hx2 : x.2 = 0 := by
          haveI : Subsingleton (AEx.deg n) := aex_subsingleton hn0 hn1
          exact Subsingleton.elim _ _
        exact ⟨0, by rw [map_zero]; exact Prod.ext hx1.symm hx2.symm⟩

/-- Canonical isomorphism `dgTensorChain g polyAExMod ≅ polyChain (cdgaChain g)`. -/
noncomputable def dgTensorPolyTo {B : ConnCDGA ℚ} (g : Hom AEx B) (n : ℤ) :
    DGTensorSpace g polyAExMod n →ₗ[ℚ] (ℕ →₀ B.deg n) :=
    liftDGT g polyAExMod n
      (fun p q h =>
        { toFun := fun P =>
            { toFun := fun b =>
                P.mapRange (fun a => degCast ℚ B.deg h (B.mul p q (g.f p a) b)) (by simp)
              map_add' := fun b₁ b₂ => by ext j; simp
              map_smul' := fun c b => by ext j; simp }
          map_add' := fun P₁ P₂ => by ext b j; simp
          map_smul' := fun c P => by ext b j; simp })
      fun r p q h₁ h₂ a P b => by
        ext j
        simp only [polyAExMod, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_apply, g.map_mul, Finsupp.coe_smul, Pi.smul_apply]
        rw [B.mul_comm_graded r p (g.f r a) (g.f p (P j))]
        have h2 : ∀ {u v : ℤ} (huv : u = v) (x : B.deg u),
            B.mul v q (degCast ℚ B.deg huv x) b =
              degCast ℚ B.deg (congrArg (· + q) huv) (B.mul u q x b) := by
          intro u v huv x; cases huv; rfl
        rw [map_smul, LinearMap.smul_apply, map_smul, h2, degCast_trans]
        have h3 := congrArg (degCast ℚ B.deg h₂) (B.mul_assoc p r q (g.f p (P j)) (g.f r a) b)
        rw [degCast_trans] at h3
        exact congrArg (koszulSign ℚ r p • ·) h3

@[simp] lemma dgTensorPolyTo_mk {B : ConnCDGA ℚ} (g : Hom AEx B)
    (p q n : ℤ) (h : p + q = n) (P : polyAExMod.deg p) (b : B.deg q) :
    dgTensorPolyTo g n (mkDGT g polyAExMod p q n h P b) =
      P.mapRange (fun a => degCast ℚ B.deg h (B.mul p q (g.f p a) b)) (by simp) :=
  liftDGT_mk g polyAExMod n _ _ p q h P b

noncomputable def dgTensorPolyEquiv {B : ConnCDGA ℚ} (g : Hom AEx B) (n : ℤ) :
    (dgTensorChain g polyAExMod).V n ≃ₗ[ℚ] (polyChain (cdgaChain g)).V n :=
  let toP := dgTensorPolyTo g n
  let fromP : (ℕ →₀ B.deg n) →ₗ[ℚ] (dgTensorChain g polyAExMod).V n :=
    Finsupp.lsum ℚ fun j =>
      { toFun := fun b => mkDGT g polyAExMod 0 n n (zero_add n) (Finsupp.single j AEx.one) b
        map_add' := fun _ _ => mkDGT_add_right _ _ _ _ _ _ _ _ _
        map_smul' := fun _ _ => mkDGT_smul_right _ _ _ _ _ _ _ _ _ }
  LinearEquiv.ofLinearMap toP fromP
    (LinearMap.ext fun Q => by
      induction Q using Finsupp.induction_linear with
      | zero => simp
      | add Q₁ Q₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
      | single j b =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fromP, Finsupp.lsum_single,
          LinearMap.coe_mk, AddHom.coe_mk, toP, dgTensorPolyTo_mk, Finsupp.mapRange_single,
          g.map_one, B.one_mul])
    (dgt_hom_ext (f₁ := fromP.comp toP) (f₂ := LinearMap.id) fun p q h P b => by
      induction P using Finsupp.induction_linear with
      | zero => simp [mkDGT_zero_left]
      | add P₁ P₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
        rw [mkDGT_add_left, map_add, map_add, h₁, h₂]
      | single j a =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toP, dgTensorPolyTo_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_single, fromP, Finsupp.lsum_single,
          mkDGT_degCast_right]
        have hsm : polyAExMod.smulA p 0 a (Finsupp.single j AEx.one) =
            degCast ℚ polyAExMod.deg (add_zero p).symm (Finsupp.single j a) := by
          have hc : ∀ {u v : ℤ} (huv : u = v) (x : AEx.deg u),
              degCast ℚ polyAExMod.deg huv (Finsupp.single j x) =
                Finsupp.single j (degCast ℚ AEx.deg huv x) := by
            intro u v huv x; cases huv; rfl
          change Finsupp.mapRange (AEx.mul p 0 a) (map_zero _) (Finsupp.single j AEx.one) = _
          rw [Finsupp.mapRange_single, hc]
          congr 1
          apply degCast_injective AEx.deg (add_zero p)
          rw [degCast_trans, degCast_rfl]
          exact AEx.mul_one p a
        have := mkDGT_smulA g polyAExMod p 0 q n (by omega) (by omega)
          a (Finsupp.single j AEx.one) b
        rw [hsm, mkDGT_degCast_left, koszulSign_zero_right, one_smul] at this
        exact this.symm)

@[simp] lemma dgTensorPolyEquiv_mk {B : ConnCDGA ℚ} (g : Hom AEx B)
    (p q n : ℤ) (h : p + q = n) (P : polyAExMod.deg p) (b : B.deg q) :
    dgTensorPolyEquiv g n (mkDGT g polyAExMod p q n h P b) =
      P.mapRange (fun a => degCast ℚ B.deg h (B.mul p q (g.f p a) b)) (by simp) :=
  dgTensorPolyTo_mk g p q n h P b

lemma dgTensor_discLoc_homology {B' : ConnCDGA ℚ} {g : Hom AEx B'} {q : Hom B' BEx}
    (hqg : q.comp g = fEx) (hq : IsQuasiIso q) (hg : IsKFlat g)
    (s : R) (hsev : ev0 s = 0) :
    (dgTensorChain g (discMod (Localization.Away s))).PosExact ∧
      Nonempty ((dgTensorChain g (discMod (Localization.Away s))).H 0 ≃ₗ[R]
        (Localization.Away (s * xR) × Localization.Away (s * yR))) := by
  have h1 : (dgTensorMap g (koszulAug s)).IsQIso :=
    kflat_preserves_qiso hg (koszulAug s) (koszulAug_isQIso s hsev)
  let eP := dgTensorPolyEquiv g
  have heP_d : ∀ (n : ℤ) (z : (dgTensorChain g polyAExMod).V n),
      eP (n - 1) ((dgTensorChain g polyAExMod).d n z) =
        (polyChain (cdgaChain g)).d n (eP n z) := fun n z =>
    LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (eP (n - 1)).toLinearMap.comp ((dgTensorChain g polyAExMod).d n))
      (f₂ := ((polyChain (cdgaChain g)).d n).comp (eP n).toLinearMap) fun p q h P b => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change eP (n - 1) (dgTensorD g polyAExMod n (mkDGT g polyAExMod p q n h P b)) = _
      rw [dgTensorD_mk, map_add, map_smul]
      ext j
      change (dgTensorPolyTo g (n - 1) _ + paritySign ℚ p • dgTensorPolyTo g (n - 1) _) j =
        B'.d n ((dgTensorPolyTo g n (mkDGT g polyAExMod p q n h P b)) j)
      rw [dgTensorPolyTo_mk, dgTensorPolyTo_mk, dgTensorPolyTo_mk]
      simp only [polyAExMod, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        cdga_d_degCast, B'.d_mul, g.map_d, map_add, map_smul, degCast_trans]) z
  have heP_act : ∀ (n : ℤ) (r : R) (z : (dgTensorChain g polyAExMod).V n),
      eP n ((dgTensorChain g polyAExMod).act n r z) =
        (polyChain (cdgaChain g)).act n r (eP n z) := fun n r z =>
    LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (eP n).toLinearMap.comp ((dgTensorChain g polyAExMod).act n r))
      (f₂ := ((polyChain (cdgaChain g)).act n r).comp (eP n).toLinearMap) fun p q h P b => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change dgTensorPolyTo g n (dgTensorActR g polyAExMod n r
          (mkDGT g polyAExMod p q n h P b)) =
        Finsupp.mapRange.linearMap (act0 B' n (g.f 0 r))
          (dgTensorPolyTo g n (mkDGT g polyAExMod p q n h P b))
      rw [show dgTensorActR g polyAExMod n r (mkDGT g polyAExMod p q n h P b) =
        mkDGT g polyAExMod p q n h P (act0 B' q (g.f 0 r) b) from
        liftDGT_mk g polyAExMod n _ _ p q h P b, dgTensorPolyTo_mk, dgTensorPolyTo_mk]
      ext j
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        cdga_mul_act0_right, cdga_act0_degCast]) z
  have heP_endo : ∀ (n : ℤ) (z : (dgTensorChain g polyAExMod).V n),
      eP n ((dgTensorMap g (polyAExLocEndo s)).f n z) =
        (polyLocEndo (cdgaChain g) s).f n (eP n z) := fun n z =>
    LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (eP n).toLinearMap.comp ((dgTensorMap g (polyAExLocEndo s)).f n))
      (f₂ := ((polyLocEndo (cdgaChain g) s).f n).comp (eP n).toLinearMap) fun p q h P b => by
      induction P using Finsupp.induction_linear with
      | zero => simp [mkDGT_zero_left]
      | add P₁ P₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂ ⊢
        rw [mkDGT_add_left, map_add, map_add, map_add, map_add, h₁, h₂]
      | single j a =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dgTensorMap, dgTensorMapFun_mk,
          LinearMap.coe_mk, AddHom.coe_mk, polyAExLocEndo,
          Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
          show mkDGT g polyAExMod p q n h
              (Finsupp.single (j + 1) (act0 AEx p s a) - Finsupp.single j a) b =
            mkDGT g polyAExMod p q n h (Finsupp.single (j + 1) (act0 AEx p s a)) b -
              mkDGT g polyAExMod p q n h (Finsupp.single j a) b by
            rw [sub_eq_add_neg, mkDGT_add_left,
              show -Finsupp.single j a = (-1 : ℚ) • Finsupp.single j a by simp,
              mkDGT_smul_left]; simp [sub_eq_add_neg],
          map_sub, polyLocEndo, cdgaChain]
        change (dgTensorPolyTo g n (mkDGT g polyAExMod p q n h
              (Finsupp.single (j + 1) (act0 AEx p s a)) b) -
            dgTensorPolyTo g n (mkDGT g polyAExMod p q n h (Finsupp.single j a) b)) = _
        rw [dgTensorPolyTo_mk, dgTensorPolyTo_mk, Finsupp.mapRange_single,
          Finsupp.mapRange_single]
        symm
        let step : ℕ → B'.deg n →ₗ[ℚ] (ℕ →₀ B'.deg n) := fun k =>
          (Finsupp.lsingle (k + 1)).comp (act0 B' n (g.f 0 s)) - Finsupp.lsingle k
        let vb : B'.deg n := degCast ℚ B'.deg h (B'.mul p q (g.f p a) b)
        have hep : eP n (mkDGT g polyAExMod p q n h (Finsupp.single j a) b) =
            Finsupp.single j vb :=
          (dgTensorPolyTo_mk g p q n h (Finsupp.single j a) b).trans
            (Finsupp.mapRange_single
              (f := fun a' => degCast ℚ B'.deg h (B'.mul p q (g.f p a') b))
              (hf := by rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]))
        rw [hep]
        change (Finsupp.single j vb).sum (fun k x => step k x) = _
        refine (@Finsupp.sum_single_index ℕ (B'.deg n) (ℕ →₀ B'.deg n) _ _ j vb
          (fun k x => step k x) (map_zero (step j))).trans ?_
        simp only [step, vb, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
        symm; congr 2
        change degCast ℚ B'.deg h
            (B'.mul p q (g.f p (degCast ℚ AEx.deg (zero_add p) (AEx.mul 0 p s a))) b) =
          act0 B' n (g.f 0 s) (degCast ℚ B'.deg h (B'.mul p q (g.f p a) b))
        rw [degCast_nat g.f, g.map_mul 0 p s a]
        have hmul : ∀ {u v : ℤ} (huv : u = v) (x : B'.deg u),
            B'.mul v q (degCast ℚ B'.deg huv x) b =
              degCast ℚ B'.deg (congrArg (· + q) huv) (B'.mul u q x b) := by
          intro u v huv x; cases huv; rfl
        have hdh : ∀ {u v : ℤ} (huv : u = v) (x : B'.deg u),
            HEq (degCast ℚ B'.deg huv x) x := by
          intro u v huv x; cases huv; exact HEq.rfl
        have hact0 : ∀ {u v : ℤ} (huv : u = v) (x : B'.deg u),
            HEq (act0 B' v (g.f 0 s) (degCast ℚ B'.deg huv x)) (B'.mul 0 u (g.f 0 s) x) := by
          intro u v huv x; cases huv; exact hdh (zero_add u) _
        rw [hmul]
        have hL1 := hdh h (degCast ℚ B'.deg (congrArg (· + q) (zero_add p))
          (B'.mul (0 + p) q (B'.mul 0 p (g.f 0 s) (g.f p a)) b))
        have hL2 := hdh (congrArg (· + q) (zero_add p))
          (B'.mul (0 + p) q (B'.mul 0 p (g.f 0 s) (g.f p a)) b)
        have hL3 := (hdh (add_assoc 0 p q)
          (B'.mul (0 + p) q (B'.mul 0 p (g.f 0 s) (g.f p a)) b)).symm
        have hL4 := heq_of_eq (B'.mul_assoc 0 p q (g.f 0 s) (g.f p a) b)
        have hL5 := (hact0 h (B'.mul p q (g.f p a) b)).symm
        exact eq_of_heq (hL1.trans (hL2.trans (hL3.trans (hL4.trans hL5))))) z
  let αP := RChainMap.ofEquiv eP heP_d heP_act
  have hαP : αP.IsQIso := RChainMap.isQIso_ofEquiv eP heP_d heP_act
  have h2 := coneMap_isQIso (dgTensorMap g (polyAExLocEndo s))
    (polyLocEndo (cdgaChain g) s) αP heP_endo hαP
  have hCone : (dgTensorConeMap g (polyAExLocEndo s)).IsQIso :=
    dgTensorConeMap_isQIso g (polyAExLocEndo s)
  -- Compare `polyChain (cdgaChain g)` with `polyChain (cdgaChain fEx)` along `q`
  have hqM := q_chainMap_isQIso hqg hq
  let qCh : RChainMap (cdgaChain g) (cdgaChain fEx) :=
    ⟨q.f, q.map_d, fun n r x => by
      change q.f n (degCast ℚ B'.deg (zero_add n) (B'.mul 0 n (g.f 0 r) x)) =
        degCast ℚ BEx.deg (zero_add n) (BEx.mul 0 n (fEx.f 0 r) (q.f n x))
      rw [degCast_nat q.f, q.map_mul, ← show (q.comp g).f 0 r = fEx.f 0 r by rw [hqg]]; rfl⟩
  have hPq := polyChain_map_isQIso qCh hqM
  let Pq : RChainMap (polyChain (cdgaChain g)) (polyChain (cdgaChain fEx)) :=
    ⟨fun n => Finsupp.mapRange.linearMap (qCh.f n),
      fun n P => by ext j; exact qCh.map_d n (P j),
      fun n r P => by ext j; exact qCh.map_act n r (P j)⟩
  have h3 := coneMap_isQIso (polyLocEndo (cdgaChain g) s) (polyLocEndo (cdgaChain fEx) s) Pq
    (fun n P => by
      induction P using Finsupp.induction_linear with
      | zero => simp
      | add P₁ P₂ ha hb => simp only [map_add] at ha hb ⊢; exact congrArg₂ (· + ·) ha hb
      | single j x =>
        dsimp only [Pq, polyLocEndo, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lsum_single,
          LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, map_sub]
        rw [qCh.map_act]) hPq
  have hpe : (dgTensorChain g (discMod (Localization.Away s))).PosExact :=
    (RChain.posExact_iff h1).mp ((RChain.posExact_iff hCone).mpr
      ((RChain.posExact_iff h2).mpr ((RChain.posExact_iff h3).mpr (bex_polyLocCone_posExact s))))
  have heq0 : (dgTensorChain g (discMod (Localization.Away s))).H 0 ≃ₗ[R]
      (Localization.Away (s * xR) × Localization.Away (s * yR)) :=
    (RChainMap.equivH0 h1).symm.trans ((RChainMap.equivH0 hCone).trans
      ((RChainMap.equivH0 h2).trans ((RChainMap.equivH0 h3).trans (bex_polyLocCone_H0Equiv s))))
  exact ⟨hpe, ⟨heq0⟩⟩

/-! ### Section 7: Derived Cech conerve `CechSpace g m`, vanishing homology, and disproof -/

lemma cechGen_ext_cast {B : ConnCDGA ℚ} {m : ℕ} {n : ℤ} {x y : CechGen B m n}
    (hd : x.degs = y.degs)
    (hv : ∀ j : Fin (m + 1), degCast ℚ B.deg (congrFun hd j) (x.vals j) = y.vals j) : x = y := by
  cases x with | mk dx sx vx =>
  cases y with | mk dy sy vy =>
  dsimp only at hd hv
  subst hd
  have : vx = vy := funext fun j => hv j
  subst this
  rfl

lemma cechGen_ext {B : ConnCDGA ℚ} {m : ℕ} {n : ℤ} {x y : CechGen B m n}
    (hd : x.degs = y.degs)
    (hv : ∀ j : Fin (m + 1), HEq (x.vals j) (y.vals j)) : x = y := by
  cases x with | mk dx sx vx =>
  cases y with | mk dy sy vy =>
  dsimp only at hd hv
  subst hd
  have : vx = vy := funext fun j => eq_of_heq (hv j)
  subst this
  rfl

@[simp] lemma degCast_zero (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {a b : ℤ} (h : a = b) : degCast ℚ E h 0 = 0 := map_zero _

@[simp] lemma degCast_eq_iff_heq (E : ℤ → Type) [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℚ (E n)] {a b : ℤ} (h : a = b) (x : E a) (y : E b) :
    degCast ℚ E h x = y ↔ HEq x y := by
  cases h; exact heq_iff_eq.symm

@[simp] lemma eq_degCast_iff_heq (E : ℤ → Type) [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℚ (E n)] {a b : ℤ} (h : a = b) (x : E b) (y : E a) :
    x = degCast ℚ E h y ↔ HEq x y := by
  cases h; exact heq_iff_eq.symm

@[simp] lemma degCast_heq (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {a b : ℤ} (h : a = b) (x : E a) : HEq (degCast ℚ E h x) x := by
  cases h; exact HEq.rfl

@[simp] lemma heq_degCast (E : ℤ → Type) [∀ n, AddCommMonoid (E n)] [∀ n, Module ℚ (E n)]
    {a b : ℤ} (h : a = b) (x : E a) : HEq x (degCast ℚ E h x) := by
  cases h; exact HEq.rfl

@[simp] lemma degCast_heq_left (E : ℤ → Type) [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℚ (E n)] {a b : ℤ} (h : a = b) (x : E a) {β : Type} (y : β) :
    HEq (degCast ℚ E h x) y ↔ HEq x y := by
  cases h; rfl

@[simp] lemma degCast_heq_right (E : ℤ → Type) [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℚ (E n)] {a b : ℤ} (h : a = b) {β : Type} (x : β) (y : E a) :
    HEq x (degCast ℚ E h y) ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_ndrec_heq_left (E : ℤ → Type) {a b : ℤ} (h : a = b) (x : E a)
    {β : Type} (y : β) : HEq (@Eq.ndrec ℤ a E x b h) y ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_ndrec_heq_right (E : ℤ → Type) {a b : ℤ} (h : a = b) {β : Type} (x : β)
    (y : E a) : HEq x (@Eq.ndrec ℤ a E y b h) ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_rec_heq_left (E : ℤ → Type) {a b : ℤ} (h : a = b) (x : E a)
    {β : Type} (y : β) : HEq (@Eq.rec ℤ a (fun t _ => E t) x b h) y ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_rec_heq_right (E : ℤ → Type) {a b : ℤ} (h : a = b) {β : Type} (x : β)
    (y : E a) : HEq x (@Eq.rec ℤ a (fun t _ => E t) y b h) ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_mpr_heq_left (E : ℤ → Type) {a b : ℤ} (h : b = a) (x : E a)
    {β : Type} (y : β) : HEq (h ▸ x : E b) y ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_mpr_heq_right (E : ℤ → Type) {a b : ℤ} (h : b = a) {β : Type} (x : β)
    (y : E a) : HEq x (h ▸ y : E b) ↔ HEq x y := by
  cases h; rfl

@[simp] lemma eq_mpr_heq_self (E : ℤ → Type) {a b : ℤ} (h : b = a) (x : E a) :
    HEq (h ▸ x : E b) x := by
  cases h; exact HEq.rfl

@[simp] lemma heq_eq_mpr_self (E : ℤ → Type) {a b : ℤ} (h : b = a) (x : E a) :
    HEq x (h ▸ x : E b) := by
  cases h; exact HEq.rfl

@[simp] lemma eq_mpr_smul_cdga (B : ConnCDGA ℚ) {a b : ℤ} (h : b = a) (c : ℚ) (x : B.deg a) :
    (h ▸ (c • x) : B.deg b) = c • (h ▸ x : B.deg b) := by
  cases h; rfl

@[simp] lemma cdga_d_eq_mpr_simp (B : ConnCDGA ℚ) {a b : ℤ} (h : b = a) (x : B.deg a) :
    B.d b (h ▸ x : B.deg b) = degCast ℚ B.deg (congrArg (· - 1) h.symm) (B.d a x) := by
  cases h; rfl

@[simp] lemma cdga_mul_eq_mpr_right_simp (B : ConnCDGA ℚ) (p : ℤ) {q₁ q₂ : ℤ} (h : q₂ = q₁)
    (a : B.deg p) (b : B.deg q₁) :
    B.mul p q₂ a (h ▸ b : B.deg q₂) =
      degCast ℚ B.deg (congrArg (p + ·) h.symm) (B.mul p q₁ a b) := by
  cases h; rfl

@[simp] lemma cdga_d_degCast_simp (B : ConnCDGA ℚ) {a b : ℤ} (h : a = b) (x : B.deg a) :
    B.d b (degCast ℚ B.deg h x) = degCast ℚ B.deg (congrArg (· - 1) h) (B.d a x) := by
  cases h; rfl

@[simp] lemma cdga_mul_degCast_right_simp (B : ConnCDGA ℚ) (p : ℤ) {q₁ q₂ : ℤ} (h : q₁ = q₂)
    (a : B.deg p) (b : B.deg q₁) :
    B.mul p q₂ a (degCast ℚ B.deg h b) = degCast ℚ B.deg (congrArg (p + ·) h) (B.mul p q₁ a b) := by
  cases h; rfl

@[simp] lemma cdga_mul_degCast_left_simp (B : ConnCDGA ℚ) {p₁ p₂ : ℤ} (q : ℤ) (h : p₁ = p₂)
    (a : B.deg p₁) (b : B.deg q) :
    B.mul p₂ q (degCast ℚ B.deg h a) b = degCast ℚ B.deg (congrArg (· + q) h) (B.mul p₁ q a b) := by
  cases h; rfl

@[simp] lemma eq_ndrec_degCast {B : ConnCDGA ℚ} {a b : ℤ} (h : a = b) (u : B.deg a) :
    (@Eq.ndrec ℤ a B.deg u b h : B.deg b) = degCast ℚ B.deg h u := by
  cases h; rfl

lemma eq_rec_symm_degCast {B : ConnCDGA ℚ} {a b : ℤ} (h : b = a) (u : B.deg a) :
    (h ▸ u : B.deg b) = degCast ℚ B.deg h.symm u := by
  cases h; rfl

@[simp] lemma cast_degCast {B : ConnCDGA ℚ} {a b : ℤ} (h : a = b) (u : B.deg a) :
    cast (congrArg B.deg h) u = degCast ℚ B.deg h u := by
  cases h; rfl

@[simp] lemma eq_rec_eq_degCast {B : ConnCDGA ℚ} {a b : ℤ} (h : a = b) (u : B.deg a) :
    (h ▸ u : B.deg b) = degCast ℚ B.deg h u := by
  cases h; rfl

noncomputable def mkCech {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) : CechSpace g m n :=
  Submodule.Quotient.mk (Finsupp.single x 1)

lemma mkCech_updVal_add {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) (u₁ u₂ : B.deg (x.degs i)) :
    mkCech g (x.updVal i (u₁ + u₂)) = mkCech g (x.updVal i u₁) + mkCech g (x.updVal i u₂) := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inl ⟨x, i, u₁, u₂, rfl⟩))

lemma mkCech_updVal_smul {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) (c : ℚ) (u : B.deg (x.degs i)) :
    mkCech g (x.updVal i (c • u)) = c • mkCech g (x.updVal i u) := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inl ⟨x, i, c, u, rfl⟩)))

lemma mkCech_updVal_zero {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) : mkCech g (x.updVal i 0) = 0 := by
  simpa using mkCech_updVal_smul g x i 0 0

lemma updVal_self {B : ConnCDGA ℚ} {m : ℕ} {n : ℤ} (x : CechGen B m n) (i : Fin (m + 1)) :
    x.updVal i (x.vals i) = x := by
  refine cechGen_ext rfl fun j => ?_
  dsimp only [CechGen.updVal, degCast_rfl]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma mkCech_eq_zero_of_val_zero {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) (hi : x.vals i = 0) : mkCech g x = 0 := by
  rw [← updVal_self x i, hi, mkCech_updVal_zero]

lemma mkCech_act {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (r : ℤ) (a : A.deg r) (d₀ : Fin (m + 1) → ℤ) (hs : r + ∑ j, d₀ j = n)
    (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)) :
    mkCech g (cechActGen g r a d₀ hs v 0) =
      koszulSign ℚ r (prefDeg d₀ i) • mkCech g (cechActGen g r a d₀ hs v i) := by
  rw [← sub_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Or.inr (Or.inr ⟨r, a, d₀, hs, v, i, rfl⟩)))

lemma cech_hom_ext {A B : ConnCDGA ℚ} {g : Hom A B} {m : ℕ} {n : ℤ}
    {W : Type} [AddCommGroup W] [Module ℚ W] {f₁ f₂ : CechSpace g m n →ₗ[ℚ] W}
    (h : ∀ x : CechGen B m n, f₁ (mkCech g x) = f₂ (mkCech g x)) : f₁ = f₂ := by
  ext z
  refine Submodule.Quotient.induction_on _ z fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact f₁.map_zero.trans f₂.map_zero.symm
  | add v₁ v₂ h₁ h₂ =>
    exact (f₁.map_add (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂)).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans
        (f₂.map_add (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂)).symm)
  | single x c =>
    have hs : (Submodule.Quotient.mk (p := cechRel g m n) (Finsupp.single x c) :
        CechSpace g m n) = c • mkCech g x := by
      rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℚ) by simp,
        Submodule.Quotient.mk_smul]; rfl
    rw [hs]; exact (f₁.map_smul c _).trans
      ((congrArg (c • ·) (h x)).trans (f₂.map_smul c _).symm)

lemma diffAt_updVal_add {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i j : Fin (m + 1)) (u₁ u₂ : B.deg (x.degs i)) :
    mkCech g ((x.updVal i (u₁ + u₂)).diffAt j) =
      mkCech g ((x.updVal i u₁).diffAt j) + mkCech g ((x.updVal i u₂).diffAt j) := by
  by_cases hij : j = i
  · subst hij
    let h : (if j = j then x.degs j - 1 else x.degs j) = x.degs j - 1 := if_pos rfl
    have heq : ∀ u : B.deg (x.degs j),
        (x.updVal j u).diffAt j = (x.diffAt j).updVal j (degCast ℚ B.deg h.symm (B.d _ u)) := by
      intro u
      refine cechGen_ext rfl fun l => ?_
      dsimp only [CechGen.diffAt, CechGen.updVal, degCast_rfl]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceDIte]
        exact (eq_mpr_heq_self B.deg h _).trans (heq_degCast B.deg _ _)
      · simp [hlj]
    rw [heq, heq, heq, map_add, map_add]; exact mkCech_updVal_add g (x.diffAt j) j _ _
  · let h : (if i = j then x.degs i - 1 else x.degs i) = x.degs i := if_neg (Ne.symm hij)
    have heq : ∀ u : B.deg (x.degs i),
        (x.updVal i u).diffAt j = (x.diffAt j).updVal i (degCast ℚ B.deg h.symm u) := by
      intro u
      refine cechGen_ext rfl fun l => ?_
      dsimp only [CechGen.diffAt, CechGen.updVal, degCast_rfl]
      by_cases hli : l = i
      · subst hli
        simp only [dif_neg (Ne.symm hij), ↓reduceDIte]
        exact (eq_mpr_heq_self B.deg h _).trans (heq_degCast B.deg _ _)
      · by_cases hlj : l = j
        · subst hlj; simp only [dif_neg hli, ↓reduceDIte]; exact HEq.rfl
        · simp only [dif_neg hli, dif_neg hlj]; exact HEq.rfl
    rw [heq, heq, heq, map_add]; exact mkCech_updVal_add g (x.diffAt j) i _ _

lemma diffAt_updVal_smul {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i j : Fin (m + 1)) (c : ℚ) (u : B.deg (x.degs i)) :
    mkCech g ((x.updVal i (c • u)).diffAt j) =
      c • mkCech g ((x.updVal i u).diffAt j) := by
  by_cases hij : j = i
  · subst hij
    let h : (if j = j then x.degs j - 1 else x.degs j) = x.degs j - 1 := if_pos rfl
    have heq : ∀ w : B.deg (x.degs j),
        (x.updVal j w).diffAt j = (x.diffAt j).updVal j (degCast ℚ B.deg h.symm (B.d _ w)) := by
      intro w
      refine cechGen_ext rfl fun l => ?_
      dsimp only [CechGen.diffAt, CechGen.updVal, degCast_rfl]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceDIte]
        exact (eq_mpr_heq_self B.deg h _).trans (heq_degCast B.deg _ _)
      · simp [hlj]
    rw [heq, heq, map_smul, map_smul]; exact mkCech_updVal_smul g (x.diffAt j) j c _
  · let h : (if i = j then x.degs i - 1 else x.degs i) = x.degs i := if_neg (Ne.symm hij)
    have heq : ∀ w : B.deg (x.degs i),
        (x.updVal i w).diffAt j = (x.diffAt j).updVal i (degCast ℚ B.deg h.symm w) := by
      intro w
      refine cechGen_ext rfl fun l => ?_
      dsimp only [CechGen.diffAt, CechGen.updVal, degCast_rfl]
      by_cases hli : l = i
      · subst hli
        simp only [dif_neg (Ne.symm hij), ↓reduceDIte]
        exact (eq_mpr_heq_self B.deg h _).trans (heq_degCast B.deg _ _)
      · by_cases hlj : l = j
        · subst hlj; simp only [dif_neg hli, ↓reduceDIte]; exact HEq.rfl
        · simp only [dif_neg hli, dif_neg hlj]; exact HEq.rfl
    rw [heq, heq, map_smul]; exact mkCech_updVal_smul g (x.diffAt j) i c _

lemma cechPreD_actGen {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (r : ℤ) (a : A.deg r) (d₀ : Fin (m + 1) → ℤ) (hs : r + ∑ j, d₀ j = n)
    (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)) :
    let x₀ : CechGen B m (∑ j, d₀ j) := ⟨d₀, rfl, v⟩
    cechPreD g m n (Finsupp.single (cechActGen g r a d₀ hs v i) 1) =
      paritySign ℚ (prefDeg d₀ i) •
        mkCech g (cechActGen g (r - 1) (A.d r a) d₀
          ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v i) +
      ∑ j : Fin (m + 1),
        paritySign ℚ (if i < j then r + prefDeg d₀ j else
            if j = i then r + prefDeg d₀ j else prefDeg d₀ j) •
          mkCech g (cechActGen g r a (x₀.diffAt j).degs
            (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals i) := by
  intro x₀
  simp only [cechPreD, Finsupp.linearCombination_single, one_smul]
  have hsplit : ∀ j : Fin (m + 1),
      paritySign ℚ (prefDeg (cechActGen g r a d₀ hs v i).degs j) •
          mkCech g ((cechActGen g r a d₀ hs v i).diffAt j) =
        (if j = i then paritySign ℚ (prefDeg d₀ i) •
            mkCech g (cechActGen g (r - 1) (A.d r a) d₀
              ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v i)
          else 0) +
        paritySign ℚ (if i < j then r + prefDeg d₀ j else
            if j = i then r + prefDeg d₀ j else prefDeg d₀ j) •
          mkCech g (cechActGen g r a (x₀.diffAt j).degs
            (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals i) := by
    intro j
    let y := cechActGen g r a d₀ hs v i
    by_cases hji : j = i
    · subst hji
      have hp : prefDeg y.degs j = prefDeg d₀ j := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne : l ≠ j := ne_of_lt (Finset.mem_filter.mp hl).2
        simp [y, cechActGen, hne]
      rw [if_pos rfl, if_neg (lt_irrefl j), if_pos rfl, hp]
      let yd := y.diffAt j
      have hhi : yd.degs j = r + d₀ j - 1 := by simp [yd, y, CechGen.diffAt, cechActGen]
      let u₁ : B.deg (yd.degs j) := degCast ℚ B.deg
        ((sub_add_eq_add_sub r 1 (d₀ j)).trans hhi.symm)
        (B.mul (r - 1) (d₀ j) (g.f (r - 1) (A.d r a)) (v j))
      let u₂ : B.deg (yd.degs j) := paritySign ℚ r • degCast ℚ B.deg
        ((add_sub_assoc r (d₀ j) 1).symm.trans hhi.symm)
        (B.mul r (d₀ j - 1) (g.f r a) (B.d (d₀ j) (v j)))
      have hyd : yd = yd.updVal j (u₁ + u₂) := by
        refine cechGen_ext rfl fun l => ?_
        dsimp only [CechGen.updVal, degCast_rfl]
        by_cases hlj : l = j
        · subst hlj
          simp only [dif_pos rfl, yd, CechGen.diffAt, y, cechActGen, eq_rec_eq_degCast]
          simp only [↓reduceDIte, ↓reduceIte, cdga_d_degCast, B.d_mul, ← g.map_d, map_add,
            map_smul, degCast_trans]
          exact HEq.rfl
        · simp [hlj]
      have hu1 : yd.updVal j u₁ = cechActGen g (r - 1) (A.d r a) d₀
          ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v j := by
        refine cechGen_ext (funext fun l => by
          by_cases h : l = j <;> simp [CechGen.updVal, yd, CechGen.diffAt, y, cechActGen, h]; omega)
          fun l => by
            by_cases h : l = j
            · subst h; simp [CechGen.updVal, cechActGen, u₁, eq_rec_eq_degCast]
            · simp [CechGen.updVal, yd, CechGen.diffAt, y, cechActGen, h, eq_rec_eq_degCast]
      have hu2 : mkCech g (yd.updVal j u₂) = paritySign ℚ r •
          mkCech g (cechActGen g r a (x₀.diffAt j).degs
            (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals j) := by
        dsimp only [u₂]
        rw [mkCech_updVal_smul]
        congr 2
        refine cechGen_ext (funext fun l => by
          by_cases h : l = j <;>
            simp [CechGen.updVal, yd, CechGen.diffAt, y, cechActGen, x₀, h]; omega)
          fun l => by
            by_cases h : l = j
            · subst h
              simp [CechGen.updVal, cechActGen, x₀, CechGen.diffAt]
            · simp [CechGen.updVal, yd, CechGen.diffAt, y, cechActGen, x₀, h, eq_rec_eq_degCast]
      change paritySign ℚ (prefDeg d₀ j) • mkCech g yd = _
      rw [hyd, mkCech_updVal_add, hu1, hu2, smul_add, smul_smul, paritySign_add,
        mul_comm (paritySign ℚ (prefDeg d₀ j)) (paritySign ℚ r)]
    · rw [if_neg hji, zero_add]
      have hgen : y.diffAt j = cechActGen g r a (x₀.diffAt j).degs
          (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals i := by
        have hdegs : (y.diffAt j).degs = (cechActGen g r a (x₀.diffAt j).degs
            (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs])
            (x₀.diffAt j).vals i).degs := funext fun l => by
          dsimp only [y, cechActGen, CechGen.diffAt, x₀]
          split_ifs <;> omega
        refine cechGen_ext hdegs fun l => ?_
        have hm : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂) (w : B.deg a₁),
            B.mul r a₂ (g.f r a) (degCast ℚ B.deg ha w) =
              degCast ℚ B.deg (congrArg (r + ·) ha) (B.mul r a₁ (g.f r a) w) := by
          intro a₁ a₂ ha w; cases ha; rfl
        dsimp only [y, cechActGen, CechGen.diffAt, x₀]
        by_cases hli : l = i
        · subst hli; have hne : l ≠ j := Ne.symm hji
          simp only [dif_neg hne, ↓reduceDIte, eq_rec_eq_degCast, hm, degCast_trans]
          exact (degCast_heq B.deg _ _).trans (heq_degCast B.deg _ _)
        · by_cases hlj : l = j
          · subst hlj
            simp only [↓reduceDIte, dif_neg hli, eq_rec_eq_degCast, cdga_d_degCast, degCast_trans]
            exact (degCast_heq B.deg _ _).trans (heq_degCast B.deg _ _)
          · simp only [dif_neg hlj, dif_neg hli, eq_rec_eq_degCast, degCast_trans, degCast_rfl]
            exact (degCast_heq B.deg _ _).trans (heq_degCast B.deg _ _)
      have hpref : prefDeg y.degs j =
          if i < j then r + prefDeg d₀ j else if j = i then r + prefDeg d₀ j else prefDeg d₀ j := by
        rw [if_neg hji]
        by_cases hij : i < j
        · rw [if_pos hij]
          have : prefDeg y.degs j =
              ∑ l ∈ Finset.univ.filter (· < j), ((if l = i then r else 0) + d₀ l) :=
            Finset.sum_congr rfl fun l _ => by
              by_cases h : l = i <;> simp [y, cechActGen, h]
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq',
            if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)]; rfl
        · rw [if_neg hij]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hne : l ≠ i := fun h => hij (h ▸ (Finset.mem_filter.mp hl).2)
          simp [y, cechActGen, hne]
      rw [hgen, hpref]
  change ∑ j : Fin (m + 1), paritySign ℚ (prefDeg _ j) • mkCech g _ = _
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cechRel_le_ker_preD {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ) :
    cechRel g m n ≤ LinearMap.ker (cechPreD g m n) := by
  refine Submodule.span_le.mpr fun w hw => ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
  rcases hw with ⟨x, i, u₁, u₂, rfl⟩ | ⟨x, i, c, u, rfl⟩ | ⟨r, a, d₀, hs, v, i, rfl⟩
  · simp only [map_sub, cechPreD, Finsupp.linearCombination_single, one_smul]
    change (∑ j, paritySign ℚ (prefDeg x.degs j) • mkCech g ((x.updVal i (u₁ + u₂)).diffAt j)) -
      (∑ j, paritySign ℚ (prefDeg x.degs j) • mkCech g ((x.updVal i u₁).diffAt j)) -
      (∑ j, paritySign ℚ (prefDeg x.degs j) • mkCech g ((x.updVal i u₂).diffAt j)) = 0
    simp only [diffAt_updVal_add, smul_add, Finset.sum_add_distrib]
    abel
  · simp only [map_sub, map_smul, cechPreD, Finsupp.linearCombination_single, one_smul]
    change (∑ j, paritySign ℚ (prefDeg x.degs j) • mkCech g ((x.updVal i (c • u)).diffAt j)) -
      c • (∑ j, paritySign ℚ (prefDeg x.degs j) • mkCech g ((x.updVal i u).diffAt j)) = 0
    simp only [diffAt_updVal_smul, Finset.smul_sum, smul_comm (paritySign ℚ _) c, sub_self]
  · rw [map_sub, map_smul, cechPreD_actGen, cechPreD_actGen, smul_add]
    by_cases hi0 : i = 0
    · subst hi0
      have hp0 : prefDeg d₀ 0 = 0 := Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
      simp [hp0, koszulSign_zero_right]
    · have hp0 : prefDeg d₀ 0 = 0 := Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
      have hterm1 : paritySign ℚ (prefDeg d₀ 0) •
            mkCech g (cechActGen g (r - 1) (A.d r a) d₀
              ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v 0) =
          koszulSign ℚ r (prefDeg d₀ i) • (paritySign ℚ (prefDeg d₀ i) •
            mkCech g (cechActGen g (r - 1) (A.d r a) d₀
              ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v i)) := by
        rw [hp0, paritySign_zero, one_smul,
          mkCech_act g (r - 1) (A.d r a) d₀
            ((sub_add_eq_add_sub r 1 (∑ l, d₀ l)).trans (congrArg (· - 1) hs)) v i,
          smul_smul,
          koszulSign_sub_left, koszulSign_one_left]
      have hterm2 : ∀ j : Fin (m + 1),
          let x₀ : CechGen B m (∑ l, d₀ l) := ⟨d₀, rfl, v⟩
          paritySign ℚ (if (0 : Fin (m + 1)) < j then r + prefDeg d₀ j else
              if j = 0 then r + prefDeg d₀ j else prefDeg d₀ j) •
            mkCech g (cechActGen g r a (x₀.diffAt j).degs
              (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals 0) =
          koszulSign ℚ r (prefDeg d₀ i) •
            (paritySign ℚ (if i < j then r + prefDeg d₀ j else
              if j = i then r + prefDeg d₀ j else prefDeg d₀ j) •
            mkCech g (cechActGen g r a (x₀.diffAt j).degs
              (by rw [(x₀.diffAt j).sum_eq, ← add_sub_assoc, hs]) (x₀.diffAt j).vals i)) := by
        intro j x₀
        have h0j : (if (0 : Fin (m + 1)) < j then r + prefDeg d₀ j else
            if j = 0 then r + prefDeg d₀ j else prefDeg d₀ j) = r + prefDeg d₀ j := by
          by_cases hj : j = 0
          · simp [hj]
          · rw [if_pos (Fin.pos_of_ne_zero hj)]
        rw [h0j, mkCech_act g r a (x₀.diffAt j).degs _ (x₀.diffAt j).vals i, smul_smul, smul_smul]
        congr 1
        by_cases hji : j < i
        · rw [if_neg (not_lt_of_gt hji), if_neg (ne_of_lt hji)]
          have hpd : prefDeg (x₀.diffAt j).degs i = prefDeg d₀ i - 1 := by
            have : prefDeg (x₀.diffAt j).degs i =
                ∑ l ∈ Finset.univ.filter (· < i), (d₀ l + if l = j then -1 else 0) :=
              Finset.sum_congr rfl fun l _ => by
                by_cases h : l = j <;> simp [x₀, CechGen.diffAt, h]; omega
            rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq',
              if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)]; rfl
          rw [hpd, paritySign_add, koszulSign_sub_right, koszulSign_one_right]
          calc paritySign ℚ r * paritySign ℚ (prefDeg d₀ j) *
                (koszulSign ℚ r (prefDeg d₀ i) * paritySign ℚ r)
              = (paritySign ℚ r * paritySign ℚ r) *
                  (koszulSign ℚ r (prefDeg d₀ i) * paritySign ℚ (prefDeg d₀ j)) := by ring
            _ = koszulSign ℚ r (prefDeg d₀ i) * paritySign ℚ (prefDeg d₀ j) := by
                rw [paritySign_mul_self, one_mul]
        · have hpd : prefDeg (x₀.diffAt j).degs i = prefDeg d₀ i :=
            Finset.sum_congr rfl fun l hl => by
              have hne : l ≠ j := fun h => hji (h ▸ (Finset.mem_filter.mp hl).2)
              simp [x₀, CechGen.diffAt, hne]
          have hij : (if i < j then r + prefDeg d₀ j else
              if j = i then r + prefDeg d₀ j else prefDeg d₀ j) = r + prefDeg d₀ j := by
            by_cases he : j = i
            · simp [he]
            · rw [if_pos (lt_of_le_of_ne (not_lt.mp hji) (Ne.symm he))]
          rw [hpd, hij, mul_comm]
      rw [hterm1, Finset.smul_sum, Finset.sum_congr rfl fun j _ => hterm2 j, sub_self]

lemma cechD_mk {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ} (x : CechGen B m n) :
    cechD g m n (mkCech g x) =
      ∑ i : Fin (m + 1), paritySign ℚ (prefDeg x.degs i) • mkCech g (x.diffAt i) := by
  classical
  have h : cechRel g m n ≤ LinearMap.ker (cechPreD g m n) := cechRel_le_ker_preD g m n
  change (if h' : cechRel g m n ≤ LinearMap.ker (cechPreD g m n) then
    Submodule.liftQ (cechRel g m n) (cechPreD g m n) h' else 0) (mkCech g x) = _
  rw [dif_pos h]
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ) ..).trans (one_smul _ _))

lemma prefDeg_insertNth_zero {m : ℕ} (d₀ : Fin (m + 1) → ℤ) (l : Fin (m + 2)) (i : Fin (m + 1)) :
    prefDeg (l.insertNth (α := fun _ => ℤ) 0 d₀) (l.succAbove i) = prefDeg d₀ i := by
  unfold prefDeg
  have hsum := Fin.sum_univ_succAbove
    (fun j : Fin (m + 2) =>
      if j < l.succAbove i then l.insertNth (α := fun _ => ℤ) 0 d₀ j else 0) l
  simp only [Finset.sum_filter] at hsum ⊢
  rw [hsum, l.insertNth_apply_same (α := fun _ => ℤ), ite_self, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [l.insertNth_apply_succAbove (α := fun _ => ℤ)]
  by_cases hji : j < i
  · rw [if_pos (Fin.succAbove_lt_succAbove_iff.mpr hji), if_pos hji]
  · rw [if_neg (mt Fin.succAbove_lt_succAbove_iff.mp hji), if_neg hji]

lemma cechRel_le_ker_preCoface {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ)
    (l : Fin (m + 2)) : cechRel g m n ≤ LinearMap.ker (cechPreCoface g m n l) := by
  have hupd : ∀ (x : CechGen B m n) (i : Fin (m + 1)) (u : B.deg (x.degs i)),
      (x.updVal i u).cofaceAt l =
        (x.cofaceAt l).updVal (l.succAbove i)
          (degCast ℚ B.deg (l.insertNth_apply_succAbove (α := fun _ => ℤ) 0 x.degs i).symm u) := by
    intro x i u
    refine cechGen_ext rfl fun j => ?_
    by_cases hjl : j = l
    · subst j; simp [CechGen.cofaceAt, CechGen.updVal, (Fin.succAbove_ne l i).symm]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjl
      by_cases hti : t = i
      · subst hti; simp [CechGen.cofaceAt, CechGen.updVal]
      · have hne : l.succAbove t ≠ l.succAbove i := mt Fin.succAbove_right_inj.mp hti
        simp [CechGen.cofaceAt, CechGen.updVal, hti, hne]
  have hact : ∀ (r : ℤ) (a : A.deg r) (d₀ : Fin (m + 1) → ℤ) (hs : r + ∑ j, d₀ j = n)
      (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)),
      (cechActGen g r a d₀ hs v i).cofaceAt l =
        cechActGen g r a (l.insertNth (α := fun _ => ℤ) 0 d₀)
          (by
            rw [Fin.sum_univ_succAbove _ l, l.insertNth_apply_same, zero_add]
            simpa [l.insertNth_apply_succAbove] using hs)
          (l.insertNth (α := fun j => B.deg (l.insertNth (α := fun _ => ℤ) 0 d₀ j))
            ((l.insertNth_apply_same (α := fun _ => ℤ) 0 d₀).symm ▸ B.one)
            (fun j => (l.insertNth_apply_succAbove (α := fun _ => ℤ) 0 d₀ j).symm ▸ v j))
          (l.succAbove i) := by
    intro r a d₀ hs v i
    refine cechGen_ext (funext fun j => by
      by_cases hjl : j = l
      · subst j; simp [CechGen.cofaceAt, cechActGen, (Fin.succAbove_ne l i).symm]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjl
        simp [CechGen.cofaceAt, cechActGen, Fin.succAbove_right_inj]) fun j => by
      by_cases hjl : j = l
      · subst j; simp [CechGen.cofaceAt, cechActGen, (Fin.succAbove_ne l i).symm]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjl
        by_cases hti : t = i
        · subst hti; simp [CechGen.cofaceAt, cechActGen]
        · have hne : l.succAbove t ≠ l.succAbove i := mt Fin.succAbove_right_inj.mp hti
          simp [CechGen.cofaceAt, cechActGen, hti, hne]
  refine Submodule.span_le.mpr fun w hw => ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
  have hpc : ∀ y : CechGen B m n,
      cechPreCoface g m n l (Finsupp.single y 1) = mkCech g (y.cofaceAt l) := fun y =>
    (Finsupp.linearCombination_single (R := ℚ)
      (v := fun z : CechGen B m n => mkCech g (z.cofaceAt l))
      (a := y) (c := (1 : ℚ))).trans (one_smul _ _)
  rcases hw with ⟨x, i, u₁, u₂, rfl⟩ | ⟨x, i, c, u, rfl⟩ | ⟨r, a, d₀, hs, v, i, rfl⟩
  · rw [map_sub, map_sub, hpc, hpc, hpc, hupd, hupd, hupd, map_add]
    erw [mkCech_updVal_add g (x.cofaceAt l) (l.succAbove i)]; abel
  · rw [map_sub, map_smul, hpc, hpc, hupd, hupd, map_smul]
    erw [mkCech_updVal_smul g (x.cofaceAt l) (l.succAbove i)]; exact sub_self _
  · rw [map_sub, map_smul, hpc, hpc]
    rw [hact, hact]
    have hp0 : prefDeg d₀ 0 = 0 := Finset.sum_eq_zero fun j hj =>
      absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
    have hmk : ∀ (d₁ : Fin (m + 2) → ℤ) (hs₁ : r + ∑ j, d₁ j = n) (v₁ : ∀ j, B.deg (d₁ j))
        (j : Fin (m + 1)), d₁ = l.insertNth (α := fun _ => ℤ) 0 d₀ →
        koszulSign ℚ r (prefDeg d₀ j) • mkCech g (cechActGen g r a d₁ hs₁ v₁ (l.succAbove j)) =
          mkCech g (cechActGen g r a d₁ hs₁ v₁ 0) := by
      rintro _ hs₁ v₁ j rfl
      rw [← prefDeg_insertNth_zero d₀ l j]
      exact (mkCech_act g r a _ hs₁ v₁ (l.succAbove j)).symm
    have hmk0 : ∀ (d₁ : Fin (m + 2) → ℤ) (hs₁ : r + ∑ j, d₁ j = n) (v₁ : ∀ j, B.deg (d₁ j)),
        d₁ = l.insertNth (α := fun _ => ℤ) 0 d₀ →
        mkCech g (cechActGen g r a d₁ hs₁ v₁ (l.succAbove 0)) =
          mkCech g (cechActGen g r a d₁ hs₁ v₁ 0) := by
      rintro _ hs₁ v₁ rfl
      have h1 := hmk _ hs₁ v₁ 0 rfl
      rw [hp0, koszulSign_zero_right, one_smul] at h1; exact h1
    rw [hmk _ _ _ i rfl, hmk0 _ _ _ rfl, sub_self]

lemma cechCoface_mk {A B : ConnCDGA ℚ} (g : Hom A B) {m : ℕ} {n : ℤ}
    (l : Fin (m + 2)) (x : CechGen B m n) :
    cechCoface g m n l (mkCech g x) = mkCech g (x.cofaceAt l) := by
  classical
  have h : cechRel g m n ≤ LinearMap.ker (cechPreCoface g m n l) := cechRel_le_ker_preCoface g m n l
  change (if h' : cechRel g m n ≤ LinearMap.ker (cechPreCoface g m n l) then
    Submodule.liftQ (cechRel g m n) (cechPreCoface g m n l) h' else 0) (mkCech g x) = _
  rw [dif_pos h]
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ) ..).trans (one_smul _ _))

lemma cechD_sq {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ) (z : CechSpace g m n) :
    cechD g m (n - 1) (cechD g m n z) = 0 := by
  refine LinearMap.congr_fun (cech_hom_ext
    (f₁ := (cechD g m (n - 1)).comp (cechD g m n)) (f₂ := 0) fun x => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cechD_mk, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  have hdiag : ∀ i : Fin (m + 1), mkCech g ((x.diffAt i).diffAt i) = 0 := fun i => by
    refine mkCech_eq_zero_of_val_zero g _ i ?_
    have hz : ∀ {a b : ℤ} (h : b = a) (u : B.deg a), u = 0 → (h ▸ u : B.deg b) = 0 := by
      intro a b h u hu; cases h; exact hu
    have hd2 : ∀ {a b : ℤ} (h : b = a) (u : B.deg a),
        B.d b (h ▸ u) = degCast ℚ B.deg (congrArg (· - 1) h.symm) (B.d a u) := by
      intro a b h u; cases h; rfl
    dsimp only [CechGen.diffAt]
    simp only [↓reduceDIte]
    refine hz (if_pos rfl) _ ?_
    rw [hd2 (if_pos rfl), B.d_sq, map_zero]
  have hcomm : ∀ i j : Fin (m + 1), i ≠ j →
      (x.diffAt i).diffAt j = (x.diffAt j).diffAt i := fun i j hij => by
    refine cechGen_ext (funext fun l => by
      dsimp only [CechGen.diffAt]; split_ifs <;> rfl) fun l => by
      by_cases hli : l = i
      · subst hli; simp [CechGen.diffAt, hij, eq_rec_eq_degCast]
      · by_cases hlj : l = j
        · subst hlj; simp [CechGen.diffAt, hli, eq_rec_eq_degCast, cdga_d_degCast]
        · simp [CechGen.diffAt, hli, hlj, eq_rec_eq_degCast]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_)
    (fun p _ hp => fun h => by
      have hij : p.1 = p.2 := (congrArg Prod.fst h).symm
      rw [hij, hdiag, smul_zero] at hp
      exact hp rfl)
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun _ _ => rfl)
  rcases p with ⟨i, j⟩
  dsimp only
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · rw [hcomm j i (Ne.symm hij), ← add_smul]
    suffices paritySign ℚ (prefDeg x.degs i) * paritySign ℚ (prefDeg (x.diffAt i).degs j) +
        paritySign ℚ (prefDeg x.degs j) * paritySign ℚ (prefDeg (x.diffAt j).degs i) = 0 by
      rw [this, zero_smul]
    have hpd : ∀ a b : Fin (m + 1), a ≠ b →
        prefDeg (x.diffAt a).degs b = if a < b then prefDeg x.degs b - 1 else prefDeg x.degs b := by
      intro a b _
      by_cases hab : a < b
      · rw [if_pos hab]
        have : prefDeg (x.diffAt a).degs b =
            ∑ l ∈ Finset.univ.filter (· < b), (x.degs l + if l = a then -1 else 0) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases h : l = a <;> simp [CechGen.diffAt, h]; omega
        rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq',
          if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)]; rfl
      · rw [if_neg hab]
        exact Finset.sum_congr rfl fun l hl => by
          have hne : l ≠ a := fun h => hab (h ▸ (Finset.mem_filter.mp hl).2)
          simp [CechGen.diffAt, hne]
    rw [hpd i j hij, hpd j i (Ne.symm hij)]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, if_neg (not_lt_of_gt h), paritySign_sub, paritySign_one]; ring
    · rw [if_neg (not_lt_of_gt h), if_pos h, paritySign_sub, paritySign_one]; ring

lemma cechD_coface {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ) (l : Fin (m + 2))
    (z : CechSpace g m n) :
    cechD g (m + 1) n (cechCoface g m n l z) =
      cechCoface g m (n - 1) l (cechD g m n z) := by
  refine LinearMap.congr_fun (cech_hom_ext
    (f₁ := (cechD g (m + 1) n).comp (cechCoface g m n l))
    (f₂ := (cechCoface g m (n - 1) l).comp (cechD g m n)) fun x => ?_) z
  simp only [LinearMap.comp_apply, cechCoface_mk, cechD_mk, map_sum, map_smul]
  rw [Fin.sum_univ_succAbove _ l]
  have hsame : mkCech g ((x.cofaceAt l).diffAt l) = 0 := by
    refine mkCech_eq_zero_of_val_zero g _ l ?_
    have hz : ∀ {a b : ℤ} (h : b = a) (u : B.deg a), u = 0 → (h ▸ u : B.deg b) = 0 := by
      intro a b h u hu; cases h; exact hu
    have hd3 : ∀ (d : ℤ) (hd : d = 0) (u : B.deg d), u = hd ▸ B.one → B.d d u = 0 := by
      rintro _ rfl _ rfl; exact cdga_d_one B
    dsimp only [CechGen.diffAt, CechGen.cofaceAt]
    simp only [↓reduceDIte]
    exact hz (if_pos rfl) _
      (hd3 _ (l.insertNth_apply_same (α := fun _ => ℤ) 0 x.degs) _
        (l.insertNth_apply_same _ _))
  rw [hsame, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show prefDeg (x.cofaceAt l).degs (l.succAbove i) = prefDeg x.degs i from
    prefDeg_insertNth_zero x.degs l i]
  refine congrArg (fun w => paritySign ℚ (prefDeg x.degs i) • mkCech g w) ?_
  refine cechGen_ext (funext fun j => by
    by_cases hjl : j = l
    · subst j; simp [CechGen.cofaceAt, CechGen.diffAt, (Fin.succAbove_ne l i).symm]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjl
      simp [CechGen.cofaceAt, CechGen.diffAt, Fin.succAbove_right_inj]) fun j => by
    by_cases hjl : j = l
    · subst j; simp [CechGen.cofaceAt, CechGen.diffAt, (Fin.succAbove_ne l i).symm]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjl
      by_cases hti : t = i
      · subst hti; simp [CechGen.cofaceAt, CechGen.diffAt, cdga_d_degCast]
      · have hne : l.succAbove t ≠ l.succAbove i := mt Fin.succAbove_right_inj.mp hti
        simp [CechGen.cofaceAt, CechGen.diffAt, hti, hne]

lemma cechD_horiz {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ) (z : CechSpace g m n) :
    cechD g (m + 1) n (cechHoriz g m n z) = cechHoriz g m (n - 1) (cechD g m n z) := by
  simp [cechHoriz, cechD_coface]

lemma cofaceAt_comm {B : ConnCDGA ℚ} {m : ℕ} {n : ℤ} (x : CechGen B m n)
    (l₁ : Fin (m + 2)) (l₂ : Fin (m + 3)) (hle : l₂.1 ≤ l₁.1) :
    (x.cofaceAt l₁).cofaceAt l₂ =
      (x.cofaceAt ⟨l₂.1, by omega⟩).cofaceAt ⟨l₁.1 + 1, by omega⟩ := by
  let l₁' : Fin (m + 2) := ⟨l₂.1, by omega⟩
  let l₂' : Fin (m + 3) := ⟨l₁.1 + 1, by omega⟩
  have hins : ∀ {α : Type} {r : ℕ} (p : Fin (r + 1)) (a : α) (f : Fin r → α) (j : Fin (r + 1)),
      p.insertNth (α := fun _ => α) a f j =
        if hj : j.1 < p.1 then f ⟨j.1, by omega⟩
        else if hje : j.1 = p.1 then a
        else f ⟨j.1 - 1, by omega⟩ := by
    intro α r p a f j
    by_cases hjp : j = p
    · subst j; simp
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjp
      rw [p.insertNth_apply_succAbove (α := fun _ => α)]
      by_cases htp : t.castSucc < p
      · have hs : (p.succAbove t).1 = t.1 := congrArg Fin.val (Fin.succAbove_of_castSucc_lt p t htp)
        have h1 : t.1 < p.1 := htp; simp [hs, h1]
      · have hle' : p ≤ t.castSucc := le_of_not_gt htp
        have hs : (p.succAbove t).1 = t.1 + 1 :=
          congrArg Fin.val (Fin.succAbove_of_le_castSucc p t hle')
        have hp' : p.1 ≤ t.1 := hle'
        have h1 : ¬ (p.succAbove t).1 < p.1 := by omega
        have h2 : ¬ (p.succAbove t).1 = p.1 := by omega
        simp only [dif_neg h1, dif_neg h2]; congr 1; ext; dsimp; omega
  have hd : ((x.cofaceAt l₁).cofaceAt l₂).degs = ((x.cofaceAt l₁').cofaceAt l₂').degs := by
    ext j
    dsimp only [CechGen.cofaceAt]
    simp only [hins, l₁', l₂']
    by_cases h1 : j.1 < l₂.1
    · have ha : j.1 < l₁.1 := by omega
      have hb : j.1 < l₁.1 + 1 := by omega
      simp [h1, ha, hb]
    · by_cases h2 : j.1 = l₂.1
      · have hb : j.1 < l₁.1 + 1 := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos hb, dif_neg h1, dif_pos h2]
      · by_cases h3 : j.1 < l₁.1 + 1
        · have ha : j.1 - 1 < l₁.1 := by omega
          have hc : ¬ j.1 < l₂.1 := h1
          have he : ¬ j.1 = l₂.1 := h2
          simp [h1, h2, h3, ha]
        · by_cases h4 : j.1 = l₁.1 + 1
          · have ha : ¬ j.1 - 1 < l₁.1 := by omega
            have hb : j.1 - 1 = l₁.1 := by omega
            rw [dif_neg h1, dif_neg h2, dif_neg ha, dif_pos hb, dif_neg h3, dif_pos h4]
          · have ha : ¬ j.1 - 1 < l₁.1 := by omega
            have hb : ¬ j.1 - 1 = l₁.1 := by omega
            have hc : ¬ j.1 - 1 < l₂.1 := by omega
            have he : ¬ j.1 - 1 = l₂.1 := by omega
            simp [h1, h2, h3, h4, ha, hb, hc, he]
  have hinsV : ∀ {r : ℕ} (y : CechGen B r n) (p : Fin (r + 2)) (j : Fin (r + 2)),
      (if hj : j.1 < p.1 then
        ∃ h : y.degs ⟨j.1, by omega⟩ = (y.cofaceAt p).degs j,
          (y.cofaceAt p).vals j = degCast ℚ B.deg h (y.vals ⟨j.1, by omega⟩)
      else if hje : j.1 = p.1 then
        ∃ h : (0 : ℤ) = (y.cofaceAt p).degs j,
          (y.cofaceAt p).vals j = degCast ℚ B.deg h B.one
      else
        ∃ h : y.degs ⟨j.1 - 1, by omega⟩ = (y.cofaceAt p).degs j,
          (y.cofaceAt p).vals j = degCast ℚ B.deg h (y.vals ⟨j.1 - 1, by omega⟩)) := by
    intro r y p j
    by_cases hjp : j = p
    · subst j; rw [dif_neg (lt_irrefl _), dif_pos rfl]
      exact ⟨(Fin.insertNth_apply_same (α := fun _ => ℤ) p 0 y.degs).symm,
        by simp [CechGen.cofaceAt]; exact heq_degCast B.deg _ _⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjp
      by_cases htp : t.castSucc < p
      · have hs : (p.succAbove t).1 = t.1 := congrArg Fin.val (Fin.succAbove_of_castSucc_lt p t htp)
        have h1 : (p.succAbove t).1 < p.1 := by rw [hs]; exact htp
        rw [dif_pos h1]
        have ht : (⟨(p.succAbove t).1, by omega⟩ : Fin (r + 1)) = t := Fin.ext hs
        refine ⟨by rw [ht]; exact (p.insertNth_apply_succAbove (α := fun _ => ℤ) 0 y.degs t).symm,
          ?_⟩
        revert ht; generalize (⟨(p.succAbove t).1, _⟩ : Fin (r + 1)) = t'
        rintro rfl; simp [CechGen.cofaceAt]; exact heq_degCast B.deg _ _
      · have hle' : p ≤ t.castSucc := le_of_not_gt htp
        have hs : (p.succAbove t).1 = t.1 + 1 :=
          congrArg Fin.val (Fin.succAbove_of_le_castSucc p t hle')
        have hp' : p.1 ≤ t.1 := hle'
        have h1 : ¬ (p.succAbove t).1 < p.1 := by omega
        have h2 : ¬ (p.succAbove t).1 = p.1 := by omega
        rw [dif_neg h1, dif_neg h2]
        have ht : (⟨(p.succAbove t).1 - 1, by omega⟩ : Fin (r + 1)) = t := Fin.ext (by dsimp; omega)
        refine ⟨by rw [ht]; exact (p.insertNth_apply_succAbove (α := fun _ => ℤ) 0 y.degs t).symm,
          ?_⟩
        revert ht; generalize (⟨(p.succAbove t).1 - 1, _⟩ : Fin (r + 1)) = t'
        rintro rfl; simp [CechGen.cofaceAt]; exact heq_degCast B.deg _ _
  refine cechGen_ext hd fun j => ?_
  have hL := hinsV (x.cofaceAt l₁) l₂ j
  have hR := hinsV (x.cofaceAt l₁') l₂' j
  by_cases h1 : j.1 < l₂.1
  · have hb : j.1 < l₂'.1 := by dsimp [l₂']; omega
    have ha : j.1 < l₁.1 := by omega
    simp only [h1, ↓reduceDIte] at hL
    simp only [hb, ↓reduceDIte] at hR
    rcases hL with ⟨eL, hLv⟩; rcases hR with ⟨eR, hRv⟩
    have hL2 := hinsV x l₁ ⟨j.1, by omega⟩
    have hR2 := hinsV x l₁' ⟨j.1, by omega⟩
    simp only [ha, ↓reduceDIte] at hL2
    simp only [show j.1 < l₁'.1 from h1, ↓reduceDIte] at hR2
    rcases hL2 with ⟨eL2, hL2v⟩; rcases hR2 with ⟨eR2, hR2v⟩
    rw [hLv, hL2v, hRv, hR2v]
    exact (degCast_heq B.deg _ _).trans ((degCast_heq B.deg _ _).trans
      ((heq_degCast B.deg _ _).trans (heq_degCast B.deg _ _)))
  · by_cases h2 : j.1 = l₂.1
    · have hb : j.1 < l₂'.1 := by dsimp [l₂']; omega
      rw [dif_neg h1, dif_pos h2] at hL
      simp only [hb, ↓reduceDIte] at hR
      rcases hL with ⟨eL, hLv⟩; rcases hR with ⟨eR, hRv⟩
      have hR2 := hinsV x l₁' ⟨j.1, by omega⟩
      rw [dif_neg (show ¬ j.1 < l₁'.1 from h1), dif_pos (show j.1 = l₁'.1 from h2)] at hR2
      rcases hR2 with ⟨eR2, hR2v⟩
      rw [hLv, hRv, hR2v]
      exact (degCast_heq B.deg _ _).trans
        ((heq_degCast B.deg _ _).trans (heq_degCast B.deg _ _))
    · by_cases h3 : j.1 < l₁.1 + 1
      · have ha : j.1 - 1 < l₁.1 := by omega
        simp only [h1, h2, ↓reduceDIte] at hL
        simp only [show j.1 < l₂'.1 from h3, ↓reduceDIte] at hR
        rcases hL with ⟨eL, hLv⟩; rcases hR with ⟨eR, hRv⟩
        have hL2 := hinsV x l₁ ⟨j.1 - 1, by omega⟩
        have hR2 := hinsV x l₁' ⟨j.1, by omega⟩
        simp only [ha, ↓reduceDIte] at hL2
        simp only [show ¬ j.1 < l₁'.1 from h1, show ¬ j.1 = l₁'.1 from h2, ↓reduceDIte] at hR2
        rcases hL2 with ⟨eL2, hL2v⟩; rcases hR2 with ⟨eR2, hR2v⟩
        rw [hLv, hL2v, hRv, hR2v]
        exact (degCast_heq B.deg _ _).trans ((degCast_heq B.deg _ _).trans
          ((heq_degCast B.deg _ _).trans (heq_degCast B.deg _ _)))
      · by_cases h4 : j.1 = l₁.1 + 1
        · simp only [h1, h2, ↓reduceDIte] at hL
          rw [dif_neg (show ¬ j.1 < l₂'.1 from h3), dif_pos (show j.1 = l₂'.1 from h4)] at hR
          rcases hL with ⟨eL, hLv⟩; rcases hR with ⟨eR, hRv⟩
          have hL2 := hinsV x l₁ ⟨j.1 - 1, by omega⟩
          rw [dif_neg (show ¬ j.1 - 1 < l₁.1 by omega),
            dif_pos (show j.1 - 1 = l₁.1 by omega)] at hL2
          rcases hL2 with ⟨eL2, hL2v⟩
          rw [hLv, hL2v, hRv]
          exact (degCast_heq B.deg _ _).trans
            ((degCast_heq B.deg _ _).trans (heq_degCast B.deg _ _))
        · simp only [h1, h2, ↓reduceDIte] at hL
          simp only [show ¬ j.1 < l₂'.1 from h3, show ¬ j.1 = l₂'.1 from h4, ↓reduceDIte] at hR
          rcases hL with ⟨eL, hLv⟩; rcases hR with ⟨eR, hRv⟩
          have hL2 := hinsV x l₁ ⟨j.1 - 1, by omega⟩
          have hR2 := hinsV x l₁' ⟨j.1 - 1, by omega⟩
          simp only [show ¬ j.1 - 1 < l₁.1 by omega, show ¬ j.1 - 1 = l₁.1 by omega,
            ↓reduceDIte] at hL2
          simp only [show ¬ j.1 - 1 < l₁'.1 by dsimp [l₁']; omega,
            show ¬ j.1 - 1 = l₁'.1 by dsimp [l₁']; omega, ↓reduceDIte] at hR2
          rcases hL2 with ⟨eL2, hL2v⟩; rcases hR2 with ⟨eR2, hR2v⟩
          rw [hLv, hL2v, hRv, hR2v]
          exact (degCast_heq B.deg _ _).trans ((degCast_heq B.deg _ _).trans
            ((heq_degCast B.deg _ _).trans (heq_degCast B.deg _ _)))

lemma cechHoriz_sq {A B : ConnCDGA ℚ} (g : Hom A B) (m : ℕ) (n : ℤ) (z : CechSpace g m n) :
    cechHoriz g (m + 1) n (cechHoriz g m n z) = 0 := by
  refine LinearMap.congr_fun (cech_hom_ext
    (f₁ := (cechHoriz g (m + 1) n).comp (cechHoriz g m n)) (f₂ := 0) fun x => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cechHoriz, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, cechCoface_mk, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  let inv : Fin (m + 2) × Fin (m + 3) → Fin (m + 2) × Fin (m + 3) := fun p =>
    if h : p.2.1 ≤ p.1.1 then (⟨p.2.1, by omega⟩, ⟨p.1.1 + 1, by omega⟩)
    else (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩)
  refine Finset.sum_involution (fun p _ => inv p) (fun p _ => ?_)
    (fun p _ _ h => by
      dsimp only [inv] at h
      split_ifs at h with hle
      · have := congrArg (fun q : Fin (m + 2) × Fin (m + 3) => q.2.1) h; dsimp at this; omega
      · have := congrArg (fun q : Fin (m + 2) × Fin (m + 3) => q.2.1) h; dsimp at this; omega)
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun p _ => by
      dsimp only [inv]
      by_cases hle : p.2.1 ≤ p.1.1
      · rw [dif_pos hle, dif_neg (by dsimp; omega)]
        ext <;> dsimp <;> omega
      · rw [dif_neg hle, dif_pos (by dsimp; omega)]
        ext <;> dsimp <;> omega)
  rcases p with ⟨l₁, l₂⟩
  dsimp only [inv]
  by_cases hle : l₂.1 ≤ l₁.1
  · rw [dif_pos hle, cofaceAt_comm x l₁ l₂ hle, ← add_smul, ← paritySign_add, ← paritySign_add]
    have hsign : paritySign ℚ ((l₂.1 : ℤ) + ((l₁.1 + 1 : ℕ) : ℤ)) =
        -paritySign ℚ ((l₁.1 : ℤ) + (l₂.1 : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, show (l₂.1 : ℤ) + ((l₁.1 : ℤ) + 1) =
        ((l₁.1 : ℤ) + (l₂.1 : ℤ)) + 1 by ring, paritySign_add, paritySign_one]; ring
    rw [hsign, add_neg_cancel, zero_smul]
  · rw [dif_neg hle]
    have hle' : l₁.1 ≤ l₂.1 - 1 := by omega
    have hcc := (cofaceAt_comm x ⟨l₂.1 - 1, by omega⟩ ⟨l₁.1, by omega⟩ hle').symm
    have heq1 : (⟨l₁.1, by omega⟩ : Fin (m + 2)) = l₁ := Fin.ext rfl
    rw [heq1] at hcc
    have heq0 : (⟨(⟨l₂.1 - 1, by omega⟩ : Fin (m + 2)).1 + 1, by omega⟩ : Fin (m + 3)) = l₂ :=
      Fin.ext (by dsimp; omega)
    rw [heq0] at hcc; rw [hcc]
    rw [← add_smul, ← paritySign_add, ← paritySign_add]
    have hsign : paritySign ℚ (((l₁.1 : ℤ) + (l₂.1 : ℤ))) =
        -paritySign ℚ (((l₂.1 - 1 : ℕ) : ℤ) + (l₁.1 : ℤ)) := by
      have : ((l₁.1 : ℤ) + (l₂.1 : ℤ)) = (((l₂.1 - 1 : ℕ) : ℤ) + (l₁.1 : ℤ)) + 1 := by omega
      rw [this, paritySign_add, paritySign_one]; ring
    rw [hsign, neg_add_cancel, zero_smul]

/-- Left `AEx`-module action on `CechSpace g m` via slot `0`. -/
lemma cechRel_le_ker_smul0 {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (r q : ℤ) (a : AEx.deg r) :
    cechRel g m q ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ fun x : CechGen B m q =>
        mkCech g (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0)) := by
  have hupd : ∀ (x : CechGen B m q) (i : Fin (m + 1)) (u : B.deg (x.degs i)),
      cechActGen g r a (x.updVal i u).degs (by rw [(x.updVal i u).sum_eq]) (x.updVal i u).vals 0 =
        if hi : i = 0 then
          (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0).updVal 0
            (degCast ℚ B.deg (show r + x.degs 0 =
              (if (0 : Fin (m + 1)) = 0 then r + x.degs 0 else x.degs 0) from (if_pos rfl).symm)
              (B.mul r (x.degs 0) (g.f r a) (degCast ℚ B.deg (congrArg x.degs hi) u)))
        else
          (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0).updVal i
            (degCast ℚ B.deg (if_neg hi).symm u) := by
    intro x i u
    by_cases hi : i = 0
    · subst hi; rw [dif_pos rfl]
      refine cechGen_ext rfl fun j => ?_
      by_cases hj : j = 0
      · subst hj; simp [cechActGen, CechGen.updVal]; try rfl
      · simp [cechActGen, CechGen.updVal, hj]
    · rw [dif_neg hi]
      refine cechGen_ext rfl fun j => ?_
      by_cases hji : j = i
      · subst hji; simp [cechActGen, CechGen.updVal, hi, eq_rec_eq_degCast]
      · simp [cechActGen, CechGen.updVal, hji]
  refine Submodule.span_le.mpr fun w hw => ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
  have hlc : ∀ z : CechGen B m q,
      (Finsupp.linearCombination ℚ fun y : CechGen B m q =>
        mkCech g (cechActGen g r a y.degs (by rw [y.sum_eq]) y.vals 0)) (Finsupp.single z 1) =
      mkCech g (cechActGen g r a z.degs (by rw [z.sum_eq]) z.vals 0) := fun z =>
    (Finsupp.linearCombination_single (R := ℚ)
      (v := fun y : CechGen B m q => mkCech g (cechActGen g r a y.degs (by rw [y.sum_eq]) y.vals 0))
      (a := z) (c := (1 : ℚ))).trans (one_smul _ _)
  rcases hw with ⟨x, i, u₁, u₂, rfl⟩ | ⟨x, i, c, u, rfl⟩ | ⟨t, a', d₀, hs, v, i, rfl⟩
  · rw [map_sub, map_sub, hlc, hlc, hlc, hupd, hupd, hupd]
    let yx := cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0
    by_cases hi : i = 0
    · rw [dif_pos hi, dif_pos hi, dif_pos hi, map_add, map_add, map_add]
      erw [mkCech_updVal_add g yx 0]; abel
    · rw [dif_neg hi, dif_neg hi, dif_neg hi, map_add]
      erw [mkCech_updVal_add g yx i]; abel
  · rw [map_sub, map_smul, hlc, hlc, hupd, hupd]
    let yx := cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0
    by_cases hi : i = 0
    · rw [dif_pos hi, dif_pos hi, map_smul, map_smul, map_smul]
      erw [mkCech_updVal_smul g yx 0]; exact sub_self _
    · rw [dif_neg hi, dif_neg hi, map_smul]
      erw [mkCech_updVal_smul g yx i]; exact sub_self _
  · rw [map_sub, map_smul, hlc, hlc]
    by_cases hi0 : i = 0
    · subst hi0
      have hp0 : prefDeg d₀ 0 = 0 := Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
      simp [hp0, koszulSign_zero_right]
    · set y₀ := cechActGen g r a d₀ (rfl : r + ∑ j, d₀ j = r + ∑ j, d₀ j) v 0
      have hrhs : cechActGen g r a (cechActGen g t a' d₀ hs v i).degs
          (by rw [(cechActGen g t a' d₀ hs v i).sum_eq])
          (cechActGen g t a' d₀ hs v i).vals 0 =
          cechActGen g t a' y₀.degs (by rw [y₀.sum_eq, add_left_comm, hs]) y₀.vals i := by
        refine cechGen_ext (funext fun j => by
          dsimp only [y₀, cechActGen]; split_ifs <;> omega) fun j => by
          by_cases hj0 : j = 0
          · subst hj0
            have hne : (0 : Fin (m + 1)) ≠ i := Ne.symm hi0
            simp [y₀, cechActGen, hne]
          · by_cases hji : j = i
            · subst hji
              simp [y₀, cechActGen, hj0, eq_rec_eq_degCast]
            · simp [y₀, cechActGen, hj0, hji, eq_rec_eq_degCast]
      have hpd : prefDeg y₀.degs i = r + prefDeg d₀ i := by
        have : prefDeg y₀.degs i =
            ∑ l ∈ Finset.univ.filter (· < i), ((if l = 0 then r else 0) + d₀ l) :=
          Finset.sum_congr rfl fun l _ => by by_cases h : l = 0 <;> simp [y₀, cechActGen, h]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
          Finset.mem_univ, true_and, if_pos (Fin.pos_of_ne_zero hi0)]
        rfl
      have hpull := mkCech_act g t a' y₀.degs (by rw [y₀.sum_eq, add_left_comm, hs]) y₀.vals i
      rw [hpd, koszulSign_add_right] at hpull
      have hcomm : mkCech g (cechActGen g r a (cechActGen g t a' d₀ hs v 0).degs
          (by rw [(cechActGen g t a' d₀ hs v 0).sum_eq])
          (cechActGen g t a' d₀ hs v 0).vals 0) =
          koszulSign ℚ r t • mkCech g (cechActGen g t a' y₀.degs
            (by rw [y₀.sum_eq, add_left_comm, hs]) y₀.vals 0) := by
        let z := cechActGen g t a' y₀.degs (by rw [y₀.sum_eq, add_left_comm, hs]) y₀.vals 0
        let z' : CechGen B m (r + q) := ⟨z.degs, z.sum_eq, z.vals⟩
        have hl : cechActGen g r a (cechActGen g t a' d₀ hs v 0).degs
            (by rw [(cechActGen g t a' d₀ hs v 0).sum_eq])
            (cechActGen g t a' d₀ hs v 0).vals 0 =
            z'.updVal 0 (koszulSign ℚ r t • z'.vals 0) := by
          refine cechGen_ext_cast (funext fun j => by
            dsimp only [z', z, y₀, cechActGen, CechGen.updVal]
            by_cases h : j = 0 <;> simp only [h, ↓reduceIte]
            exact add_left_comm r t (d₀ 0)) fun j => by
            by_cases h : j = 0
            · subst h
              have hif1 : ∀ (d : ℤ) (hd : d = t + d₀ 0) (u : B.deg d),
                  HEq u (B.mul t (d₀ 0) (g.f t a') (v 0)) →
                  B.mul r d (g.f r a) u =
                    degCast ℚ B.deg (congrArg (r + ·) hd.symm)
                      (B.mul r (t + d₀ 0) (g.f r a) (B.mul t (d₀ 0) (g.f t a') (v 0))) := by
                rintro _ rfl _ hu; cases eq_of_heq hu; rfl
              have hif2 : ∀ (d : ℤ) (hd : d = r + d₀ 0) (u : B.deg d),
                  HEq u (B.mul r (d₀ 0) (g.f r a) (v 0)) →
                  B.mul t d (g.f t a') u =
                    degCast ℚ B.deg (congrArg (t + ·) hd.symm)
                      (B.mul t (r + d₀ 0) (g.f t a') (B.mul r (d₀ 0) (g.f r a) (v 0))) := by
                rintro _ rfl _ hu; cases eq_of_heq hu; rfl
              have hm3 : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂) (w : B.deg a₁),
                  B.mul a₂ (d₀ 0) (degCast ℚ B.deg ha w) (v 0) =
                    degCast ℚ B.deg (congrArg (· + d₀ 0) ha) (B.mul a₁ (d₀ 0) w (v 0)) := by
                intro a₁ a₂ ha w; cases ha; rfl
              let d₁ : ℤ := if (0 : Fin (m + 1)) = 0 then t + d₀ 0 else d₀ 0
              let d₂ : ℤ := if (0 : Fin (m + 1)) = 0 then r + d₀ 0 else d₀ 0
              let u₁ : B.deg d₁ := (cechActGen g t a' d₀ hs v 0).vals 0
              let u₂ : B.deg d₂ := y₀.vals 0
              have hu₁ : HEq u₁ (B.mul t (d₀ 0) (g.f t a') (v 0)) := by
                dsimp only [u₁, cechActGen]; simp only [↓reduceDIte]; exact HEq.rfl
              have hu₂ : HEq u₂ (B.mul r (d₀ 0) (g.f r a) (v 0)) := by
                dsimp only [u₂, y₀, cechActGen]; simp only [↓reduceDIte]; exact HEq.rfl
              have hr₁ := hif1 d₁ (if_pos rfl) u₁ hu₁
              have hr₂ := hif2 d₂ (if_pos rfl) u₂ hu₂
              have hmid :
                  HEq (B.mul r (t + d₀ 0) (g.f r a) (B.mul t (d₀ 0) (g.f t a') (v 0)))
                    (koszulSign ℚ r t •
                      B.mul t (r + d₀ 0) (g.f t a') (B.mul r (d₀ 0) (g.f r a) (v 0))) := by
                rw [← B.mul_assoc r t (d₀ 0), ← g.map_mul, AEx.mul_comm_graded r t a a',
                  map_smul, map_smul, LinearMap.smul_apply, map_smul, degCast_nat g.f,
                  hm3, g.map_mul, ← B.mul_assoc t r (d₀ 0)]
                have hsc : ∀ {u₁ u₂ : ℤ} (hu : u₁ = u₂) (w₁ : B.deg u₁) (w₂ : B.deg u₂) (c : ℚ),
                    HEq w₁ w₂ → HEq (c • w₁) (c • w₂) := by
                  rintro u _ rfl w₁ w₂ c hw; cases eq_of_heq hw; exact HEq.rfl
                exact hsc (by omega) _ _ _
                  (((degCast_heq B.deg _ _).trans (degCast_heq B.deg _ _)).trans
                    (degCast_heq B.deg _ _).symm)
              refine eq_of_heq ?_
              have hL0 : HEq ((cechActGen g r a (cechActGen g t a' d₀ hs v 0).degs
                  (by rw [(cechActGen g t a' d₀ hs v 0).sum_eq])
                  (cechActGen g t a' d₀ hs v 0).vals 0).vals 0)
                  (B.mul r (t + d₀ 0) (g.f r a) (B.mul t (d₀ 0) (g.f t a') (v 0))) := by
                have : HEq ((cechActGen g r a (cechActGen g t a' d₀ hs v 0).degs
                    (by rw [(cechActGen g t a' d₀ hs v 0).sum_eq])
                    (cechActGen g t a' d₀ hs v 0).vals 0).vals 0)
                    (B.mul r d₁ (g.f r a) u₁) := by
                  dsimp only [cechActGen, d₁, u₁]; simp only [↓reduceDIte]; exact HEq.rfl
                exact this.trans ((heq_of_eq hr₁).trans (degCast_heq B.deg _ _))
              have hR0 : HEq ((z'.updVal 0 (koszulSign ℚ r t • z'.vals 0)).vals 0)
                  (koszulSign ℚ r t •
                    B.mul t (r + d₀ 0) (g.f t a') (B.mul r (d₀ 0) (g.f r a) (v 0))) := by
                have hzd : t + d₂ = z'.degs 0 := by
                  dsimp only [z', z, y₀, cechActGen, d₂]; exact (if_pos rfl).symm
                have hz0 : z'.vals 0 = degCast ℚ B.deg hzd (B.mul t d₂ (g.f t a') u₂) := by
                  refine eq_of_heq (HEq.trans ?_ (degCast_heq B.deg hzd _).symm)
                  dsimp only [z', z, y₀, cechActGen, d₂, u₂]
                  simp only [↓reduceDIte]; exact HEq.rfl
                have hsm : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂) (c : ℚ) (w : B.deg a₁),
                    HEq (c • degCast ℚ B.deg ha w) (c • w) := by
                  intro a₁ a₂ ha c w; cases ha; exact HEq.rfl
                dsimp only [CechGen.updVal]; simp only [↓reduceDIte]
                rw [hz0, hr₂]
                exact (hsm _ _ _).trans (hsm _ _ _)
              exact (degCast_heq B.deg _ _).trans (hL0.trans (hmid.trans hR0.symm))
            · refine eq_of_heq ?_
              dsimp only [z', z, y₀, cechActGen, CechGen.updVal]
              simp only [dif_neg h, eq_rec_eq_degCast]
              exact ((degCast_heq B.deg _ _).trans
                  ((degCast_heq B.deg _ _).trans (degCast_heq B.deg _ (v j)))).trans
                ((degCast_heq B.deg _ _).trans (degCast_heq B.deg _ (v j))).symm
        rw [hl, mkCech_updVal_smul, updVal_self]
      rw [hrhs, hcomm, hpull, smul_smul, koszulSign_comm t r, ← mul_assoc, koszulSign_mul_self,
        one_mul, sub_self]

noncomputable def cechSmul0 {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (r q : ℤ)
    (a : AEx.deg r) : CechSpace g m q →ₗ[ℚ] CechSpace g m (r + q) :=
  Submodule.liftQ (cechRel g m q)
    (Finsupp.linearCombination ℚ fun x : CechGen B m q =>
      mkCech g (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0))
    (cechRel_le_ker_smul0 g m r q a)

@[simp] lemma cechSmul0_mk {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (r q : ℤ)
    (a : AEx.deg r) (x : CechGen B m q) :
    cechSmul0 g m r q a (mkCech g x) =
      mkCech g (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0) :=
  (Submodule.liftQ_apply (cechRel g m q) _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ)
      (v := fun z : CechGen B m q =>
        mkCech g (cechActGen g r a z.degs (by rw [z.sum_eq]) z.vals 0))
      (a := x) (c := (1 : ℚ))).trans (one_smul _ _))

noncomputable abbrev cechDGMod {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) : DGMod AEx where
  deg := CechSpace g m
  d := cechD g m
  d_sq := cechD_sq g m
  smulA r q :=
    { toFun := cechSmul0 g m r q
      map_add' := fun a₁ a₂ => cech_hom_ext
          (f₁ := cechSmul0 g m r q (a₁ + a₂))
          (f₂ := cechSmul0 g m r q a₁ + cechSmul0 g m r q a₂) fun x => by
        let y := cechActGen g r (a₁ + a₂) x.degs (by rw [x.sum_eq]) x.vals 0
        have heq : ∀ a : AEx.deg r, cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0 =
            y.updVal 0 (degCast ℚ B.deg (show r + x.degs 0 =
              (if (0 : Fin (m + 1)) = 0 then r + x.degs 0 else x.degs 0) from (if_pos rfl).symm)
              (B.mul r (x.degs 0) (g.f r a) (x.vals 0))) :=
          fun a => cechGen_ext rfl fun j => by
            by_cases h : j = 0
            · subst h; simp [y, cechActGen, CechGen.updVal]; try rfl
            · simp [y, cechActGen, CechGen.updVal, h]
        have hq0 : ∀ a' : AEx.deg r,
            Submodule.liftQ (cechRel g m q)
              (Finsupp.linearCombination ℚ fun z : CechGen B m q =>
                mkCech g (cechActGen g r a' z.degs (by rw [z.sum_eq]) z.vals 0))
              (cechRel_le_ker_smul0 g m r q a') (mkCech g x) =
            mkCech g (cechActGen g r a' x.degs (by rw [x.sum_eq]) x.vals 0) := fun a' =>
          (Submodule.liftQ_apply _ _ _).trans
            ((Finsupp.linearCombination_single (R := ℚ)
              (v := fun z : CechGen B m q =>
                mkCech g (cechActGen g r a' z.degs (by rw [z.sum_eq]) z.vals 0))
              (a := x) (c := (1 : ℚ))).trans (one_smul _ _))
        refine (hq0 (a₁ + a₂)).trans ((?_ : _ =
            mkCech g (cechActGen g r a₁ x.degs (by rw [x.sum_eq]) x.vals 0) +
            mkCech g (cechActGen g r a₂ x.degs (by rw [x.sum_eq]) x.vals 0)).trans
          (congrArg₂ (· + ·) (hq0 a₁).symm (hq0 a₂).symm))
        rw [heq (a₁ + a₂), heq a₁, heq a₂, map_add, map_add, LinearMap.add_apply, map_add]
        erw [mkCech_updVal_add g y 0]
      map_smul' := fun c a => cech_hom_ext
          (f₁ := cechSmul0 g m r q (c • a))
          (f₂ := c • cechSmul0 g m r q a) fun x => by
        let y := cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0
        have heq : ∀ a' : AEx.deg r, cechActGen g r a' x.degs (by rw [x.sum_eq]) x.vals 0 =
            y.updVal 0 (degCast ℚ B.deg (show r + x.degs 0 =
              (if (0 : Fin (m + 1)) = 0 then r + x.degs 0 else x.degs 0) from (if_pos rfl).symm)
              (B.mul r (x.degs 0) (g.f r a') (x.vals 0))) :=
          fun a' => cechGen_ext rfl fun j => by
            by_cases h : j = 0
            · subst h; simp [y, cechActGen, CechGen.updVal]; try rfl
            · simp [y, cechActGen, CechGen.updVal, h]
        have hq0 : ∀ a' : AEx.deg r,
            Submodule.liftQ (cechRel g m q)
              (Finsupp.linearCombination ℚ fun z : CechGen B m q =>
                mkCech g (cechActGen g r a' z.degs (by rw [z.sum_eq]) z.vals 0))
              (cechRel_le_ker_smul0 g m r q a') (mkCech g x) =
            mkCech g (cechActGen g r a' x.degs (by rw [x.sum_eq]) x.vals 0) := fun a' =>
          (Submodule.liftQ_apply _ _ _).trans
            ((Finsupp.linearCombination_single (R := ℚ)
              (v := fun z : CechGen B m q =>
                mkCech g (cechActGen g r a' z.degs (by rw [z.sum_eq]) z.vals 0))
              (a := x) (c := (1 : ℚ))).trans (one_smul _ _))
        refine (hq0 (c • a)).trans ((?_ : _ =
            c • mkCech g (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0)).trans
          (congrArg (c • ·) (hq0 a).symm))
        rw [heq (c • a), heq a, (g.f r).map_smul, (B.mul r (x.degs 0)).map_smul,
          LinearMap.smul_apply, map_smul]
        erw [mkCech_updVal_smul g y 0] }
  one_smulA q z := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (x : CechGen B m u),
        degCast ℚ (CechSpace g m) huv (mkCech g x) =
          mkCech g ⟨x.degs, x.sum_eq.trans huv, x.vals⟩ := by
      intro u v huv x; cases huv; rfl
    refine LinearMap.congr_fun (cech_hom_ext
      (f₁ := (degCast ℚ (CechSpace g m) (zero_add q)).comp (cechSmul0 g m 0 q AEx.one))
      (f₂ := LinearMap.id) fun x => ?_) z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, cechSmul0_mk]
    rw [hc]
    congr 1
    refine cechGen_ext (funext fun j => by by_cases h : j = 0 <;> simp [cechActGen, h]) fun j => by
      by_cases h : j = 0
      · subst h; simp only [cechActGen, ↓reduceDIte, eq_rec_eq_degCast, degCast_heq_left,
          g.map_one]
        exact (degCast_heq B.deg (zero_add (x.degs 0)) _).symm.trans
          (heq_of_eq (B.one_mul (x.degs 0) (x.vals 0)))
      · simp [cechActGen, h, eq_rec_eq_degCast]
  mul_smulA p q t a b z := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (x : CechGen B m u),
        degCast ℚ (CechSpace g m) huv (mkCech g x) =
          mkCech g ⟨x.degs, x.sum_eq.trans huv, x.vals⟩ := by
      intro u v huv x; cases huv; rfl
    refine LinearMap.congr_fun (cech_hom_ext
      (f₁ := (degCast ℚ (CechSpace g m) (add_assoc p q t)).comp
        (cechSmul0 g m (p + q) t (AEx.mul p q a b)))
      (f₂ := (cechSmul0 g m p (q + t) a).comp (cechSmul0 g m q t b)) fun x => ?_) z
    simp only [LinearMap.comp_apply, cechSmul0_mk]
    rw [hc]
    congr 1
    refine cechGen_ext (funext fun j => by
      by_cases h : j = 0 <;> simp [cechActGen, h, add_assoc]) fun j => by
      by_cases h : j = 0
      · subst h
        have hif : ∀ (d : ℤ) (hd : d = q + x.degs 0) (u : B.deg d),
            HEq u (B.mul q (x.degs 0) (g.f q b) (x.vals 0)) →
            HEq (B.mul p d (g.f p a) u)
              (B.mul p (q + x.degs 0) (g.f p a) (B.mul q (x.degs 0) (g.f q b) (x.vals 0))) := by
          rintro _ rfl _ hu; cases eq_of_heq hu; exact HEq.rfl
        dsimp only [cechActGen]
        simp only [↓reduceDIte, eq_rec_eq_degCast, g.map_mul p q a b]
        let d₁ : ℤ := if (0 : Fin (m + 1)) = 0 then q + x.degs 0 else x.degs 0
        let u₁ : B.deg d₁ := (cechActGen g q b x.degs (by rw [x.sum_eq]) x.vals 0).vals 0
        have hu₁ : HEq u₁ (B.mul q (x.degs 0) (g.f q b) (x.vals 0)) := by
          dsimp only [u₁, cechActGen]; simp only [↓reduceDIte]; exact HEq.rfl
        exact (degCast_heq B.deg (add_assoc p q (x.degs 0)) _).symm.trans
          ((heq_of_eq (B.mul_assoc p q (x.degs 0) (g.f p a) (g.f q b) (x.vals 0))).trans
            (hif d₁ (if_pos rfl) u₁ hu₁).symm)
      · simp [cechActGen, h, eq_rec_eq_degCast]
  d_smulA r q a z := by
    have hc : ∀ {u v : ℤ} (huv : u = v) (x : CechGen B m u),
        degCast ℚ (CechSpace g m) huv (mkCech g x) =
          mkCech g ⟨x.degs, x.sum_eq.trans huv, x.vals⟩ := by
      intro u v huv x; cases huv; rfl
    let rhsL : CechSpace g m q →ₗ[ℚ] CechSpace g m (r + q - 1) :=
      (degCast ℚ (CechSpace g m) (sub_add_eq_add_sub r 1 q)).comp
        (cechSmul0 g m (r - 1) q (AEx.d r a)) +
      paritySign ℚ r • (degCast ℚ (CechSpace g m) (add_sub_assoc r q 1).symm).comp
        ((cechSmul0 g m r (q - 1) a).comp (cechD g m q))
    refine LinearMap.congr_fun (cech_hom_ext
      (f₁ := (cechD g m (r + q)).comp (cechSmul0 g m r q a)) (f₂ := rhsL) fun x => ?_) z
    simp only [rhsL, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      cechSmul0_mk]
    have hpre := cechPreD_actGen g r a x.degs (by rw [x.sum_eq]) x.vals 0
    have hcd : cechD g m (r + q) (mkCech g (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0)) =
        cechPreD g m (r + q)
          (Finsupp.single (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0) 1) := by
      have hd : cechD g m (r + q) =
          Submodule.liftQ _ _ (cechRel_le_ker_preD g m (r + q)) :=
        dif_pos (cechRel_le_ker_preD g m (r + q))
      rw [hd]; rfl
    rw [hcd, hpre]
    have hp0 : prefDeg x.degs 0 = 0 := Finset.sum_eq_zero fun j hj =>
      absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
    rw [hp0, paritySign_zero, one_smul]
    congr 1
    · rw [hc]; rfl
    · rw [cechD_mk, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : (if (0 : Fin (m + 1)) < j then r + prefDeg x.degs j
          else if j = 0 then r + prefDeg x.degs j else prefDeg x.degs j) =
          r + prefDeg x.degs j := by
        by_cases hj : j = 0
        · rw [if_neg (by rw [hj]; exact lt_irrefl _), if_pos hj]
        · rw [if_pos (Fin.pos_of_ne_zero hj)]
      rw [hij, paritySign_add, map_smul, map_smul, smul_smul, cechSmul0_mk, hc]; rfl


lemma cechSpace_neg_zero {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) {n : ℤ} (hn : n < 0)
    (z : CechSpace g m n) : z = 0 := by
  refine LinearMap.congr_fun (cech_hom_ext (f₁ := LinearMap.id) (f₂ := 0) fun x => ?_) z
  have hex : ∃ j : Fin (m + 1), x.degs j < 0 := by
    by_contra hall
    push Not at hall
    have : (0 : ℤ) ≤ ∑ j, x.degs j := Finset.sum_nonneg fun j _ => hall j
    linarith [x.sum_eq]
  rcases hex with ⟨j, hj⟩
  exact mkCech_eq_zero_of_val_zero g x j (@Subsingleton.elim _ (B.connective _ hj) _ _)

/-- Base step `m = 0`: `dgModChain (cechDGMod g 0) ≅ cdgaChain g`. -/
noncomputable def cech0Equiv {B : ConnCDGA ℚ} (g : Hom AEx B) (n : ℤ) :
    (dgModChain (cechDGMod g 0)).V n ≃ₗ[ℚ] (cdgaChain g).V n :=
  let toB : CechSpace g 0 n →ₗ[ℚ] B.deg n :=
    Submodule.liftQ (cechRel g 0 n)
      (Finsupp.linearCombination ℚ fun x : CechGen B 0 n =>
        degCast ℚ B.deg (by have := x.sum_eq; simp at this; exact this) (x.vals 0))
      (Submodule.span_le.mpr fun w hw => by
        simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
        rcases hw with ⟨x, i, u₁, u₂, rfl⟩ | ⟨x, i, c, u, rfl⟩ | ⟨r, a, d₀, hs, v, i, rfl⟩
        · cases Fin.eq_zero i
          simp only [eq_rec_eq_degCast, degCast_trans, map_sub, Finsupp.linearCombination_single,
            one_smul,
            CechGen.updVal, ↓reduceDIte, map_add]; abel
        · cases Fin.eq_zero i
          simp only [eq_rec_eq_degCast, degCast_trans, map_sub, map_smul,
            Finsupp.linearCombination_single,
            one_smul, CechGen.updVal, ↓reduceDIte, sub_self]
        · rw [Fin.eq_zero i]
          have hp0 : prefDeg d₀ 0 = 0 := Finset.sum_eq_zero fun j hj =>
            absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
          simp only [hp0, koszulSign_zero_right, one_smul, sub_self, map_zero])
  let fromB : B.deg n →ₗ[ℚ] CechSpace g 0 n :=
    { toFun := fun b => mkCech g ⟨fun _ => n, by simp, fun _ => b⟩
      map_add' := fun b₁ b₂ => by
        let x : CechGen B 0 n := ⟨fun _ => n, by simp, fun _ => 0⟩
        have h : ∀ b, (⟨fun _ => n, by simp, fun _ => b⟩ : CechGen B 0 n) = x.updVal 0 b :=
          fun b => cechGen_ext rfl fun j => by rw [Fin.eq_zero j]; simp [CechGen.updVal]
        rw [h (b₁ + b₂), h b₁, h b₂, mkCech_updVal_add]
      map_smul' := fun c b => by
        let x : CechGen B 0 n := ⟨fun _ => n, by simp, fun _ => 0⟩
        have h : ∀ b', (⟨fun _ => n, by simp, fun _ => b'⟩ : CechGen B 0 n) = x.updVal 0 b' :=
          fun b' => cechGen_ext rfl fun j => by rw [Fin.eq_zero j]; simp [CechGen.updVal]
        rw [h (c • b), h b, mkCech_updVal_smul, RingHom.id_apply] }
  LinearEquiv.ofLinearMap toB fromB
    (LinearMap.ext fun b => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact (Submodule.liftQ_apply _ _ _).trans
        (by rw [Finsupp.linearCombination_single, one_smul]; exact degCast_rfl _ b))
    (cech_hom_ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have htb : toB (mkCech g x) = degCast ℚ B.deg _ (x.vals 0) :=
        (Submodule.liftQ_apply _ _ _).trans (by rw [Finsupp.linearCombination_single, one_smul])
      change mkCech g ⟨fun _ => n, by simp, fun _ => toB (mkCech g x)⟩ = mkCech g x
      rw [htb]; congr 1
      exact cechGen_ext (funext fun j => by
          cases Fin.eq_zero j; dsimp only; exact (Fin.sum_univ_one x.degs ▸ x.sum_eq).symm)
        fun j => by cases Fin.eq_zero j; simp)

/-- Inductive step: `dgTensorChain g (cechDGMod g m) ≅ dgModChain (cechDGMod g (m + 1))`. -/
def snocGen {B : ConnCDGA ℚ} {m : ℕ} {p q n : ℤ} (h : p + q = n)
    (x : CechGen B m p) (b : B.deg q) : CechGen B (m + 1) n where
  degs := Fin.snoc x.degs q
  sum_eq := by rw [Fin.sum_univ_castSucc]; simp [x.sum_eq, h]
  vals j := Fin.lastCases (by simpa using b) (fun i => by simpa using x.vals i) j

def initGen {B : ConnCDGA ℚ} {m : ℕ} {n : ℤ} (y : CechGen B (m + 1) n) :
    CechGen B m (∑ i : Fin (m + 1), y.degs i.castSucc) where
  degs i := y.degs i.castSucc
  sum_eq := rfl
  vals i := y.vals i.castSucc

@[simp] lemma cech0Equiv_mk {B : ConnCDGA ℚ} (g : Hom AEx B) (n : ℤ) (x : CechGen B 0 n) :
    cech0Equiv g n (mkCech g x) =
      degCast ℚ B.deg (by have := x.sum_eq; simp at this; exact this) (x.vals 0) :=
  (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ) ..).trans (one_smul _ _))

noncomputable def snocLift {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) {p q n : ℤ}
    (h : p + q = n) (b : B.deg q) : CechSpace g m p →ₗ[ℚ] CechSpace g (m + 1) n :=
  Submodule.liftQ (cechRel g m p)
    (Finsupp.linearCombination ℚ fun x : CechGen B m p => mkCech g (snocGen h x b))
    (Submodule.span_le.mpr fun w hw => by
                    have hupd : ∀ (x : CechGen B m p) (i : Fin (m + 1)) (u : B.deg (x.degs i)),
                        snocGen h (x.updVal i u) b = (snocGen h x b).updVal i.castSucc
                          (degCast ℚ B.deg
                            (show x.degs i = (snocGen h x b).degs i.castSucc by
                              simp [snocGen]) u) := by
                      intro x i u
                      refine cechGen_ext rfl fun j => Fin.lastCases
                        (by simp [snocGen, CechGen.updVal, (Fin.castSucc_ne_last i).symm])
                        (fun t => by
                          dsimp only [snocGen, CechGen.updVal, degCast_rfl]
                          simp only [Fin.lastCases_castSucc, Fin.castSucc_inj, eq_rec_eq_degCast]
                          by_cases hti : t = i
                          · subst hti; simp; exact heq_degCast B.deg _ _
                          · simp [hti]) j
                    have hact : ∀ (r : ℤ) (a : AEx.deg r) (d₀ : Fin (m + 1) → ℤ)
                        (hs : r + ∑ j, d₀ j = p) (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)),
                        snocGen h (cechActGen g r a d₀ hs v i) b =
                          cechActGen g r a (Fin.snoc d₀ q)
                            (by rw [Fin.sum_univ_castSucc]; simp; omega)
                            (fun j => Fin.lastCases (by simpa using b)
                              (fun t => by simpa using v t) j) i.castSucc := by
                      intro r a d₀ hs v i
                      refine cechGen_ext (funext fun j => Fin.lastCases
                        (by simp [snocGen, cechActGen, (Fin.castSucc_ne_last i).symm])
                        (fun t => by simp [snocGen, cechActGen, Fin.castSucc_inj]) j) fun j =>
                        Fin.lastCases
                          (by simp [snocGen, cechActGen, (Fin.castSucc_ne_last i).symm,
                            eq_rec_eq_degCast])
                          (fun t => by
                            dsimp only [snocGen, cechActGen]
                            simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.castSucc_inj,
                              eq_rec_eq_degCast]
                            by_cases hti : t = i
                            · subst hti; simp
                            · simp [hti, eq_rec_eq_degCast]) j
                    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
                    rcases hw with ⟨x, i, u₁, u₂, rfl⟩ | ⟨x, i, c, u, rfl⟩ |
                        ⟨r, a, d₀, hs, v, i, rfl⟩
                    · simp only [map_sub, Finsupp.linearCombination_single, one_smul, hupd,
                        map_add, mkCech_updVal_add]; abel
                    · simp only [map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
                        hupd, mkCech_updVal_smul, sub_self]
                    · simp only [map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
                        hact, Fin.castSucc_zero]
                      have hpd : prefDeg (Fin.snoc d₀ q) i.castSucc = prefDeg d₀ i := by
                        unfold prefDeg
                        rw [Finset.sum_filter, Fin.sum_univ_castSucc]
                        simp [Fin.not_lt.mpr (Fin.le_last i.castSucc), Finset.sum_filter]
                      rw [mkCech_act g r a (Fin.snoc d₀ q) _ _ i.castSucc, hpd, sub_self])

@[simp] lemma snocLift_mk {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) {p q n : ℤ}
    (h : p + q = n) (b : B.deg q) (x : CechGen B m p) :
    snocLift g m h b (mkCech g x) = mkCech g (snocGen h x b) :=
  (Submodule.liftQ_apply (cechRel g m p) _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ)
      (v := fun z : CechGen B m p => mkCech g (snocGen h z b))
      (a := x) (c := (1 : ℚ))).trans (one_smul _ _))

noncomputable def cechSuccTo {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (n : ℤ) :
    DGTensorSpace g (cechDGMod g m) n →ₗ[ℚ] CechSpace g (m + 1) n :=
  liftDGT g (cechDGMod g m) n
    (fun p q h =>
      { toFun := fun z =>
          { toFun := fun b => snocLift g m h b z
            map_add' := fun b₁ b₂ => LinearMap.congr_fun (cech_hom_ext
              (f₁ := snocLift g m h (b₁ + b₂))
              (f₂ := snocLift g m h b₁ + snocLift g m h b₂) fun x => by
              simp only [LinearMap.add_apply, snocLift_mk]
              let y := snocGen h x 0
              have hb : ∀ b', snocGen h x b' = y.updVal (Fin.last (m + 1))
                  (degCast ℚ B.deg (Fin.snoc_last (α := fun _ => ℤ) q x.degs).symm b') :=
                fun b' => cechGen_ext rfl fun j => Fin.lastCases
                  (by simp [y, snocGen, CechGen.updVal, eq_rec_eq_degCast])
                  (fun t => by simp [y, snocGen, CechGen.updVal, Fin.castSucc_ne_last]) j
              rw [hb (b₁ + b₂), hb b₁, hb b₂, map_add]
              erw [mkCech_updVal_add g y (Fin.last (m + 1))]) z
            map_smul' := fun c b => LinearMap.congr_fun (cech_hom_ext
              (f₁ := snocLift g m h (c • b))
              (f₂ := c • snocLift g m h b) fun x => by
              simp only [LinearMap.smul_apply, snocLift_mk, RingHom.id_apply]
              let y := snocGen h x 0
              have hb : ∀ b', snocGen h x b' = y.updVal (Fin.last (m + 1))
                  (degCast ℚ B.deg (Fin.snoc_last (α := fun _ => ℤ) q x.degs).symm b') :=
                fun b' => cechGen_ext rfl fun j => Fin.lastCases
                  (by simp [y, snocGen, CechGen.updVal, eq_rec_eq_degCast])
                  (fun t => by simp [y, snocGen, CechGen.updVal, Fin.castSucc_ne_last]) j
              rw [hb (c • b), hb b, map_smul]
              erw [mkCech_updVal_smul g y (Fin.last (m + 1))]) z }
        map_add' := fun z₁ z₂ => LinearMap.ext fun b => map_add (snocLift g m h b) z₁ z₂
        map_smul' := fun c z => LinearMap.ext fun b => map_smul (snocLift g m h b) c z })
    fun r p q h₁ h₂ a z b => LinearMap.congr_fun (cech_hom_ext
      (f₁ := (snocLift g m h₁ b).comp (cechSmul0 g m r p a))
      (f₂ := koszulSign ℚ r p • snocLift g m h₂ (B.mul r q (g.f r a) b)) fun x => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, cechSmul0_mk, snocLift_mk]
        let d₀ : Fin (m + 2) → ℤ := Fin.snoc x.degs q
        let v : ∀ j, B.deg (d₀ j) := fun j =>
          Fin.lastCases (by simpa [d₀] using b) (fun t => by simpa [d₀] using x.vals t) j
        have hs : r + ∑ j, d₀ j = n := by
          dsimp [d₀]; rw [Fin.sum_univ_castSucc]; simp [x.sum_eq]; omega
        have hL : snocGen h₁ (cechActGen g r a x.degs (by rw [x.sum_eq]) x.vals 0) b =
            cechActGen g r a d₀ hs v 0 := by
          refine cechGen_ext (funext fun j => Fin.lastCases
            (by simp [snocGen, cechActGen, d₀, (Fin.last_pos).ne'])
            (fun t => by
              by_cases ht : t = 0 <;>
                simp [snocGen, cechActGen, d₀, ht, Fin.castSucc_eq_zero_iff]) j)
            fun j => Fin.lastCases
              (by simp [snocGen, cechActGen, d₀, v, (Fin.last_pos).ne', eq_rec_eq_degCast])
              (fun t => by
                dsimp only [snocGen, cechActGen, d₀, v]
                have hprL : ∀ {u₁ u₂ : ℤ} (hu : u₁ = u₂) (w : B.deg u₂),
                    HEq ((congrArg B.deg hu).mpr w) w := by
                  intro u₁ u₂ hu w; cases hu; exact HEq.rfl
                have hprM : ∀ (d : ℤ) (hd : d = x.degs 0) (w : B.deg (x.degs 0)),
                    HEq (B.mul r (x.degs 0) (g.f r a) w)
                      (B.mul r d (g.f r a) ((congrArg B.deg hd).mpr w)) := by
                  rintro _ rfl _; exact HEq.rfl
                simp only [Fin.lastCases_castSucc, Fin.castSucc_eq_zero_iff, eq_rec_eq_degCast]
                by_cases ht : t = 0
                · subst ht
                  simp only [↓reduceDIte]
                  let dA : Fin (m + 1) → ℤ := fun l => if l = 0 then r + x.degs l else x.degs l
                  have h1 := hprL (Fin.snoc_castSucc (α := fun _ => ℤ) q dA (0 : Fin (m + 1)))
                    (degCast ℚ B.deg (show r + x.degs 0 = dA 0 from (if_pos rfl).symm)
                      (B.mul r (x.degs 0) (g.f r a) (x.vals 0)))
                  have h2 := degCast_heq B.deg (show r + x.degs 0 = dA 0 from (if_pos rfl).symm)
                    (B.mul r (x.degs 0) (g.f r a) (x.vals 0))
                  have h3 := hprM _
                    (Fin.snoc_castSucc (α := fun _ => ℤ) q x.degs (0 : Fin (m + 1))) (x.vals 0)
                  exact h1.trans (h2.trans h3)
                · let dA : Fin (m + 1) → ℤ := fun l => if l = 0 then r + x.degs l else x.degs l
                  have h1 := hprL (Fin.snoc_castSucc (α := fun _ => ℤ) q dA t)
                    (degCast ℚ B.deg (show x.degs t = dA t from (if_neg ht).symm) (x.vals t))
                  have h2 := degCast_heq B.deg (show x.degs t = dA t from (if_neg ht).symm)
                    (x.vals t)
                  have h3 := hprL (Fin.snoc_castSucc (α := fun _ => ℤ) q x.degs t) (x.vals t)
                  have hne : t.castSucc ≠ (0 : Fin (m + 2)) :=
                    Fin.castSucc_eq_zero_iff.not.mpr ht
                  let wR : B.deg (d₀ t.castSucc) :=
                    (congrArg B.deg (Fin.snoc_castSucc (α := fun _ => ℤ) q x.degs t)).mpr
                      (x.vals t)
                  have h4 := degCast_heq B.deg
                    (show d₀ t.castSucc =
                      (if t.castSucc = 0 then r + d₀ t.castSucc else d₀ t.castSucc) from
                      (if_neg hne).symm) wR
                  simp only [dif_neg ht]
                  exact h1.trans (h2.trans (h3.symm.trans h4.symm))) j
        have hR : snocGen h₂ x (B.mul r q (g.f r a) b) =
            cechActGen g r a d₀ hs v (Fin.last (m + 1)) := by
          refine cechGen_ext (funext fun j => Fin.lastCases
            (by simp [snocGen, cechActGen, d₀])
            (fun t => by simp [snocGen, cechActGen, d₀, Fin.castSucc_ne_last]) j)
            fun j => Fin.lastCases
              (by
                simp [snocGen, cechActGen, d₀, v, eq_rec_eq_degCast])
              (fun t => by simp [snocGen, cechActGen, d₀, v, Fin.castSucc_ne_last,
                eq_rec_eq_degCast]) j
        have hpd : prefDeg d₀ (Fin.last (m + 1)) = p := by
          unfold prefDeg
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          simp [d₀, Fin.castSucc_lt_last, x.sum_eq]
        rw [hL, hR, mkCech_act g r a d₀ hs v (Fin.last (m + 1)), hpd]) z

@[simp] lemma cechSuccTo_mk {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ)
    (p q n : ℤ) (h : p + q = n) (x : CechGen B m p) (b : B.deg q) :
    cechSuccTo g m n (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b) =
      mkCech g (snocGen h x b) := by
  unfold cechSuccTo
  refine (liftDGT_mk (W := CechSpace g (m + 1) n) g (cechDGMod g m) n
    _ _ p q h (mkCech g x) b).trans ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact (Submodule.liftQ_apply (cechRel g m p) _ _).trans
    ((Finsupp.linearCombination_single (R := ℚ)
      (v := fun z : CechGen B m p => mkCech g (snocGen h z b))
      (a := x) (c := (1 : ℚ))).trans (one_smul _ _))

noncomputable def cechSuccEquiv {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (n : ℤ) :
    (dgTensorChain g (cechDGMod g m)).V n ≃ₗ[ℚ] (dgModChain (cechDGMod g (m + 1))).V n :=
  let toC := cechSuccTo g m n
  let fromPre : CechGen B (m + 1) n → DGTensorSpace g (cechDGMod g m) n := fun y =>
    mkDGT g (cechDGMod g m) (∑ i : Fin (m + 1), y.degs i.castSucc) (y.degs (Fin.last (m + 1))) n
      ((Fin.sum_univ_castSucc y.degs).symm.trans y.sum_eq)
      (mkCech g (initGen y)) (y.vals (Fin.last (m + 1)))
  let fromC : CechSpace g (m + 1) n →ₗ[ℚ] DGTensorSpace g (cechDGMod g m) n :=
    Submodule.liftQ (cechRel g (m + 1) n)
      (Finsupp.linearCombination ℚ fromPre)
      (Submodule.span_le.mpr fun w hw => by
        have hfp : ∀ z : CechGen B (m + 1) n,
            (Finsupp.linearCombination ℚ fromPre) (Finsupp.single z 1) = fromPre z := fun z =>
          (Finsupp.linearCombination_single (R := ℚ) (v := fromPre) (a := z)
            (c := (1 : ℚ))).trans (one_smul _ _)
        simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
        rcases hw with ⟨y, i, u₁, u₂, rfl⟩ | ⟨y, i, c, u, rfl⟩ | ⟨r, a, d₀, hs, v, i, rfl⟩
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨t, rfl⟩ | rfl
          · have hft : ∀ u : B.deg (y.degs t.castSucc),
                fromPre (y.updVal t.castSucc u) =
                  mkDGT g (cechDGMod g m) (∑ j : Fin (m + 1), y.degs j.castSucc)
                    (y.degs (Fin.last (m + 1))) n
                    ((Fin.sum_univ_castSucc y.degs).symm.trans y.sum_eq)
                    (mkCech g ((initGen y).updVal t u)) (y.vals (Fin.last (m + 1))) := fun u => by
              have hi : initGen (y.updVal t.castSucc u) = (initGen y).updVal t u :=
                cechGen_ext rfl fun l => by
                  dsimp only [initGen, CechGen.updVal]
                  by_cases hlt : l = t
                  · subst hlt; simp only [↓reduceDIte]; exact HEq.rfl
                  · have hne : l.castSucc ≠ t.castSucc := fun h => hlt (Fin.castSucc_inj.mp h)
                    simp only [dif_neg hlt, dif_neg hne]; exact HEq.rfl
              have hl : (y.updVal t.castSucc u).vals (Fin.last (m + 1)) =
                  y.vals (Fin.last (m + 1)) := by
                dsimp only [CechGen.updVal]; exact dif_neg (Fin.castSucc_ne_last t).symm
              dsimp only [fromPre]; rw [hi, hl]; rfl
            rw [map_sub, map_sub, hfp, hfp, hfp, hft, hft, hft]
            erw [mkCech_updVal_add g (initGen y) t u₁ u₂]
            rw [mkDGT_add_left]; abel
          · have hfl : ∀ u : B.deg (y.degs (Fin.last (m + 1))),
                fromPre (y.updVal (Fin.last (m + 1)) u) =
                  mkDGT g (cechDGMod g m) (∑ j : Fin (m + 1), y.degs j.castSucc)
                    (y.degs (Fin.last (m + 1))) n
                    ((Fin.sum_univ_castSucc y.degs).symm.trans y.sum_eq)
                    (mkCech g (initGen y)) u := fun u => by
              have hi : initGen (y.updVal (Fin.last (m + 1)) u) = initGen y :=
                cechGen_ext rfl fun l => by
                  dsimp only [initGen, CechGen.updVal]
                  rw [dif_neg (Fin.castSucc_ne_last l)]
              have hl : (y.updVal (Fin.last (m + 1)) u).vals (Fin.last (m + 1)) = u := by
                dsimp only [CechGen.updVal]; exact dif_pos rfl
              dsimp only [fromPre]; rw [hi, hl]; rfl
            rw [map_sub, map_sub, hfp, hfp, hfp, hfl, hfl, hfl, mkDGT_add_right]; abel
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨t, rfl⟩ | rfl
          · have hft : ∀ u : B.deg (y.degs t.castSucc),
                fromPre (y.updVal t.castSucc u) =
                  mkDGT g (cechDGMod g m) (∑ j : Fin (m + 1), y.degs j.castSucc)
                    (y.degs (Fin.last (m + 1))) n
                    ((Fin.sum_univ_castSucc y.degs).symm.trans y.sum_eq)
                    (mkCech g ((initGen y).updVal t u)) (y.vals (Fin.last (m + 1))) := fun u => by
              have hi : initGen (y.updVal t.castSucc u) = (initGen y).updVal t u :=
                cechGen_ext rfl fun l => by
                  dsimp only [initGen, CechGen.updVal]
                  by_cases hlt : l = t
                  · subst hlt; simp only [↓reduceDIte]; exact HEq.rfl
                  · have hne : l.castSucc ≠ t.castSucc := fun h => hlt (Fin.castSucc_inj.mp h)
                    simp only [dif_neg hlt, dif_neg hne]; exact HEq.rfl
              have hl : (y.updVal t.castSucc u).vals (Fin.last (m + 1)) =
                  y.vals (Fin.last (m + 1)) := by
                dsimp only [CechGen.updVal]; exact dif_neg (Fin.castSucc_ne_last t).symm
              dsimp only [fromPre]; rw [hi, hl]; rfl
            rw [map_sub, map_smul, hfp, hfp, hft, hft]
            erw [mkCech_updVal_smul g (initGen y) t c u]
            rw [mkDGT_smul_left, sub_self]
          · have hfl : ∀ u : B.deg (y.degs (Fin.last (m + 1))),
                fromPre (y.updVal (Fin.last (m + 1)) u) =
                  mkDGT g (cechDGMod g m) (∑ j : Fin (m + 1), y.degs j.castSucc)
                    (y.degs (Fin.last (m + 1))) n
                    ((Fin.sum_univ_castSucc y.degs).symm.trans y.sum_eq)
                    (mkCech g (initGen y)) u := fun u => by
              have hi : initGen (y.updVal (Fin.last (m + 1)) u) = initGen y :=
                cechGen_ext rfl fun l => by
                  dsimp only [initGen, CechGen.updVal]
                  rw [dif_neg (Fin.castSucc_ne_last l)]
              have hl : (y.updVal (Fin.last (m + 1)) u).vals (Fin.last (m + 1)) = u := by
                dsimp only [CechGen.updVal]; exact dif_pos rfl
              dsimp only [fromPre]; rw [hi, hl]; rfl
            rw [map_sub, map_smul, hfp, hfp, hfl, hfl, mkDGT_smul_right, sub_self]
        · simp only [map_sub, map_smul, hfp, fromPre]
          let dI : Fin (m + 1) → ℤ := fun t => d₀ t.castSucc
          let vI : ∀ t, B.deg (dI t) := fun t => v t.castSucc
          have h0_eq : ∀ t : Fin (m + 1),
              let zt := cechActGen g r a d₀ hs v t.castSucc
              fromPre zt = mkDGT g (cechDGMod g m) (r + ∑ l, dI l) (d₀ (Fin.last (m + 1))) n
                (by have hsc := Fin.sum_univ_castSucc d₀; dsimp only [dI] at *; linarith)
                (mkCech g (cechActGen g r a dI rfl vI t)) (v (Fin.last (m + 1))) := by
            intro t zt
            have hsum : (∑ l : Fin (m + 1), zt.degs l.castSucc) = r + ∑ l, dI l := by
              have : ∀ l : Fin (m + 1), zt.degs l.castSucc = (if l = t then r else 0) + dI l :=
                fun l => by by_cases h : l = t <;> simp [zt, dI, cechActGen, Fin.castSucc_inj, h]
              simp [this, Finset.sum_add_distrib]
            have hlast : zt.degs (Fin.last (m + 1)) = d₀ (Fin.last (m + 1)) :=
              if_neg (Fin.castSucc_ne_last t).symm
            have hinit : degCast ℚ (CechSpace g m) hsum (mkCech g (initGen zt)) =
                mkCech g (cechActGen g r a dI rfl vI t) := by
              have hc : ∀ {u u' : ℤ} (hu : u = u') (x : CechGen B m u),
                  degCast ℚ (CechSpace g m) hu (mkCech g x) =
                    mkCech g ⟨x.degs, x.sum_eq.trans hu, x.vals⟩ := by
                intro u u' hu x; cases hu; rfl
              rw [hc]; congr 1
              exact cechGen_ext (funext fun l => by
                simp [initGen, zt, dI, cechActGen, Fin.castSucc_inj]) fun l => by
                dsimp only [initGen, zt, cechActGen]
                simp only [Fin.castSucc_inj, eq_rec_eq_degCast]
                by_cases h : l = t <;> simp [h, eq_rec_eq_degCast, dI, vI]
            have hvlast : degCast ℚ B.deg hlast (zt.vals (Fin.last (m + 1))) =
                v (Fin.last (m + 1)) := by
              exact eq_of_heq ((degCast_heq B.deg _ _).trans (by
                dsimp only [zt, cechActGen]
                simp only [dif_neg (Fin.castSucc_ne_last t).symm, eq_rec_eq_degCast]
                exact degCast_heq B.deg _ _))
            dsimp only [fromPre]
            rw [← hinit, ← hvlast, mkDGT_degCast_left, mkDGT_degCast_right]
          refine Fin.lastCases (by
            change fromPre (cechActGen g r a d₀ hs v (Fin.castSucc 0)) -
              koszulSign ℚ r (prefDeg d₀ (Fin.last (m + 1))) •
                fromPre (cechActGen g r a d₀ hs v (Fin.last (m + 1))) = 0
            rw [h0_eq 0]
            have hpd : prefDeg d₀ (Fin.last (m + 1)) = ∑ l, dI l := by
              unfold prefDeg; rw [Finset.sum_filter, Fin.sum_univ_castSucc]
              simp [Fin.castSucc_lt_last, dI]
            have hsm := mkDGT_smulA g (cechDGMod g m) r (∑ l, dI l) (d₀ (Fin.last (m + 1))) n
              (by have hsc := Fin.sum_univ_castSucc d₀; dsimp only [dI] at *; linarith)
              (by have hsc := Fin.sum_univ_castSucc d₀; dsimp only [dI] at *; linarith)
              a (mkCech g ⟨dI, rfl, vI⟩) (v (Fin.last (m + 1)))
            have hsm0 : (cechDGMod g m).smulA r (∑ l, dI l) a (mkCech g ⟨dI, rfl, vI⟩) =
                mkCech g (cechActGen g r a dI rfl vI 0) :=
              (Submodule.liftQ_apply _ _ _).trans
                ((Finsupp.linearCombination_single (R := ℚ)
                  (v := fun z : CechGen B m (∑ l, dI l) =>
                    mkCech g (cechActGen g r a z.degs (by rw [z.sum_eq]) z.vals 0))
                  (a := ⟨dI, rfl, vI⟩) (c := (1 : ℚ))).trans (one_smul _ _))
            rw [hsm0] at hsm
            rw [hsm, hpd, sub_eq_zero]
            refine congrArg (koszulSign ℚ r (∑ l, dI l) • ·) (Eq.symm ?_)
            let zl := cechActGen g r a d₀ hs v (Fin.last (m + 1))
            have hsum : (∑ l : Fin (m + 1), zl.degs l.castSucc) = ∑ l, dI l :=
              Finset.sum_congr rfl fun l _ => if_neg (Fin.castSucc_ne_last l)
            have hlast : zl.degs (Fin.last (m + 1)) = r + d₀ (Fin.last (m + 1)) := if_pos rfl
            have hinit : degCast ℚ (CechSpace g m) hsum (mkCech g (initGen zl)) =
                mkCech g ⟨dI, rfl, vI⟩ := by
              have hc : ∀ {u u' : ℤ} (hu : u = u') (x : CechGen B m u),
                  degCast ℚ (CechSpace g m) hu (mkCech g x) =
                    mkCech g ⟨x.degs, x.sum_eq.trans hu, x.vals⟩ := by
                intro u u' hu x; cases hu; rfl
              rw [hc]; congr 1
              exact cechGen_ext (funext fun l => if_neg (Fin.castSucc_ne_last l)) fun l => by
                simp [initGen, zl, cechActGen, Fin.castSucc_ne_last, eq_rec_eq_degCast, dI, vI]
            have hvlast : degCast ℚ B.deg hlast (zl.vals (Fin.last (m + 1))) =
                B.mul r (d₀ (Fin.last (m + 1))) (g.f r a) (v (Fin.last (m + 1))) := by
              exact eq_of_heq ((degCast_heq B.deg _ _).trans (by
                dsimp only [zl, cechActGen]
                simp only [↓reduceDIte, eq_rec_eq_degCast]
                exact degCast_heq B.deg _ _))
            dsimp only [fromPre]
            rw [← hinit, ← hvlast, mkDGT_degCast_left, mkDGT_degCast_right])
            (fun t => by
              change fromPre (cechActGen g r a d₀ hs v (Fin.castSucc 0)) -
                koszulSign ℚ r (prefDeg d₀ t.castSucc) •
                  fromPre (cechActGen g r a d₀ hs v t.castSucc) = 0
              rw [h0_eq 0, h0_eq t, mkCech_act g r a dI rfl vI t, mkDGT_smul_left]
              have hpd : prefDeg d₀ t.castSucc = prefDeg dI t := by
                unfold prefDeg; rw [Finset.sum_filter, Fin.sum_univ_castSucc]
                simp [Fin.not_lt.mpr (Fin.le_last t.castSucc), Finset.sum_filter, dI]
              rw [hpd, sub_self]) i)
  LinearEquiv.ofLinearMap toC fromC
    (cech_hom_ext (f₁ := toC.comp fromC) (f₂ := LinearMap.id) fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have hf : fromC (mkCech g y) = fromPre y :=
        (Submodule.liftQ_apply _ _ _).trans
          ((Finsupp.linearCombination_single (R := ℚ) (v := fromPre) (a := y)
            (c := (1 : ℚ))).trans (one_smul _ _))
      rw [hf]; dsimp only [toC, fromPre]; rw [cechSuccTo_mk]
      congr 1
      exact cechGen_ext (funext fun j => Fin.lastCases (by simp [snocGen])
        (fun t => by simp [snocGen, initGen]) j)
        fun j => Fin.lastCases (by simp [snocGen]) (fun t => by simp [snocGen, initGen]) j)
    (dgt_hom_ext (f₁ := fromC.comp toC) (f₂ := LinearMap.id) fun p q h z b => by
      let lhsZ : CechSpace g m p →ₗ[ℚ] DGTensorSpace g (cechDGMod g m) n :=
        { toFun := fun v => fromC (toC (mkDGT g (cechDGMod g m) p q n h v b))
          map_add' := fun v₁ v₂ => by rw [mkDGT_add_left, map_add, map_add]
          map_smul' := fun c v => by rw [mkDGT_smul_left, map_smul, map_smul]; rfl }
      let rhsZ : CechSpace g m p →ₗ[ℚ] DGTensorSpace g (cechDGMod g m) n :=
        { toFun := fun v => mkDGT g (cechDGMod g m) p q n h v b
          map_add' := fun v₁ v₂ => mkDGT_add_left _ _ _ _ _ _ _ _ _
          map_smul' := fun c v => mkDGT_smul_left _ _ _ _ _ _ _ _ _ }
      exact LinearMap.congr_fun (cech_hom_ext (f₁ := lhsZ) (f₂ := rhsZ) fun x => by
      dsimp only [lhsZ, rhsZ, LinearMap.coe_mk, AddHom.coe_mk, toC]
      rw [cechSuccTo_mk]
      refine ((Submodule.liftQ_apply _ _ _).trans
        ((Finsupp.linearCombination_single (R := ℚ) (v := fromPre)
          (a := snocGen h x b) (c := (1 : ℚ))).trans (one_smul _ _))).trans ?_
      let y := snocGen h x b
      change fromPre y = mkDGT g (cechDGMod g m) p q n h (mkCech g x) b
      have hsum : (∑ i : Fin (m + 1), y.degs i.castSucc) = p := by
        simp [y, snocGen, x.sum_eq]
      have hlast : y.degs (Fin.last (m + 1)) = q := Fin.snoc_last (α := fun _ => ℤ) q x.degs
      have hinit : degCast ℚ (CechSpace g m) hsum (mkCech g (initGen y)) = mkCech g x := by
        have hc : ∀ {u u' : ℤ} (hu : u = u') (w : CechGen B m u),
            degCast ℚ (CechSpace g m) hu (mkCech g w) =
              mkCech g ⟨w.degs, w.sum_eq.trans hu, w.vals⟩ := by
          intro u u' hu w; cases hu; rfl
        rw [hc]; congr 1
        exact cechGen_ext (funext fun t => Fin.snoc_castSucc (α := fun _ => ℤ) q x.degs t)
          fun t => by simp [initGen, y, snocGen]
      have hvlast : degCast ℚ B.deg hlast (y.vals (Fin.last (m + 1))) = b :=
        eq_of_heq ((degCast_heq B.deg _ _).trans (by
          have hpr : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂) (w : B.deg a₂),
              HEq ((congrArg B.deg ha).mpr w) w := by
            intro a₁ a₂ ha w; cases ha; exact HEq.rfl
          dsimp only [y, snocGen]; simp only [Fin.lastCases_last]
          exact hpr hlast b))
      dsimp only [fromPre]
      rw [← hinit, ← hvlast, mkDGT_degCast_left, mkDGT_degCast_right]) z)

@[simp] lemma cechSuccEquiv_mk {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ)
    (p q n : ℤ) (h : p + q = n) (x : CechGen B m p) (b : B.deg q) :
    cechSuccEquiv g m n (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b) =
      mkCech g (snocGen h x b) :=
  show cechSuccTo g m n (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b) =
    mkCech g (snocGen h x b) from cechSuccTo_mk g m p q n h x b

lemma cechSuccEquiv_chainMap_isQIso {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) :
    ∃ φ : RChainMap (dgTensorChain g (cechDGMod g m)) (dgModChain (cechDGMod g (m + 1))),
      φ.IsQIso := by
  let e := cechSuccEquiv g m
  have hd : ∀ n z, e (n - 1) ((dgTensorChain g (cechDGMod g m)).d n z) =
      (dgModChain (cechDGMod g (m + 1))).d n (e n z) := fun n z =>
    LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (e (n - 1)).toLinearMap.comp ((dgTensorChain g (cechDGMod g m)).d n))
      (f₂ := ((dgModChain (cechDGMod g (m + 1))).d n).comp (e n).toLinearMap) fun p q h u b => by
      let lhsU : CechSpace g m p →ₗ[ℚ] CechSpace g (m + 1) (n - 1) :=
        { toFun := fun v => e (n - 1) ((dgTensorChain g (cechDGMod g m)).d n
            (mkDGT g (cechDGMod g m) p q n h v b))
          map_add' := fun v₁ v₂ => by rw [mkDGT_add_left, map_add, map_add]
          map_smul' := fun c v => by rw [mkDGT_smul_left, map_smul, map_smul]; rfl }
      let rhsU : CechSpace g m p →ₗ[ℚ] CechSpace g (m + 1) (n - 1) :=
        { toFun := fun v => (dgModChain (cechDGMod g (m + 1))).d n
            (e n (mkDGT g (cechDGMod g m) p q n h v b))
          map_add' := fun v₁ v₂ => by rw [mkDGT_add_left, map_add, map_add]
          map_smul' := fun c v => by rw [mkDGT_smul_left, map_smul, map_smul]; rfl }
      exact LinearMap.congr_fun (cech_hom_ext (f₁ := lhsU) (f₂ := rhsU) fun x => by
        dsimp only [lhsU, rhsU, LinearMap.coe_mk, AddHom.coe_mk]
        change e (n - 1) (dgTensorD g (cechDGMod g m) n
            (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b)) =
          cechD g (m + 1) n (cechSuccEquiv g m n
            (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b))
        rw [dgTensorD_mk, cechSuccEquiv_mk]
        change e (n - 1)
            (mkDGT g (cechDGMod g m) (p - 1) q (n - 1) _ (cechD g m p (mkCech g x)) b +
              paritySign ℚ p • mkDGT g (cechDGMod g m) p (q - 1) (n - 1) _ (mkCech g x) (B.d q b)) =
          cechD g (m + 1) n (mkCech g (snocGen h x b))
        rw [map_add, map_smul, cechD_mk, cechD_mk]
        have hsum_mk : ∀ s : Finset (Fin (m + 1)),
            e (n - 1) (mkDGT g (cechDGMod g m) (p - 1) q (n - 1) (by omega)
              (∑ i ∈ s, paritySign ℚ (prefDeg x.degs i) • mkCech g (x.diffAt i)) b) =
            ∑ i ∈ s, paritySign ℚ (prefDeg x.degs i) •
              mkCech g (snocGen (by omega) (x.diffAt i) b) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mkDGT_zero_left]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, mkDGT_add_left, mkDGT_smul_left,
              map_add, map_smul, ih]
            rw [show e (n - 1) (mkDGT g (cechDGMod g m) (p - 1) q (n - 1) _
                (mkCech g (x.diffAt i)) b) = mkCech g (snocGen _ (x.diffAt i) b) from
              cechSuccTo_mk g m (p - 1) q (n - 1) _ (x.diffAt i) b]
        rw [hsum_mk, Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) =>
          paritySign ℚ (prefDeg (snocGen h x b).degs i) • mkCech g ((snocGen h x b).diffAt i))]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hpd : prefDeg (snocGen h x b).degs i.castSucc = prefDeg x.degs i := by
            unfold prefDeg; rw [Finset.sum_filter, Fin.sum_univ_castSucc]
            simp [snocGen, Fin.not_lt.mpr (Fin.le_last i.castSucc), Finset.sum_filter]
          rw [hpd]; congr 2
          exact cechGen_ext (funext fun j => Fin.lastCases
            (by simp [snocGen, CechGen.diffAt, (Fin.castSucc_ne_last i).symm])
            (fun t => by simp [snocGen, CechGen.diffAt, Fin.castSucc_inj]) j) fun j =>
            Fin.lastCases
              (by simp [snocGen, CechGen.diffAt, (Fin.castSucc_ne_last i).symm, eq_rec_eq_degCast])
              (fun t => by
                dsimp only [snocGen, CechGen.diffAt]
                simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.castSucc_inj,
                  eq_rec_eq_degCast]
                by_cases hti : t = i
                · subst hti; simp [eq_rec_eq_degCast, cdga_d_degCast]
                · simp [hti, eq_rec_eq_degCast]) j
        · have hpd : prefDeg (snocGen h x b).degs (Fin.last (m + 1)) = p := by
            unfold prefDeg; rw [Finset.sum_filter, Fin.sum_univ_castSucc]
            simp [snocGen, Fin.castSucc_lt_last, x.sum_eq]
          rw [hpd, show e (n - 1) (mkDGT g (cechDGMod g m) p (q - 1) (n - 1) _
              (mkCech g x) (B.d q b)) = mkCech g (snocGen _ x (B.d q b)) from
            cechSuccTo_mk g m p (q - 1) (n - 1) _ x (B.d q b)]
          congr 2
          exact cechGen_ext (funext fun j => Fin.lastCases
            (by simp [snocGen, CechGen.diffAt])
            (fun t => by simp [snocGen, CechGen.diffAt, Fin.castSucc_ne_last]) j) fun j =>
            Fin.lastCases
              (by simp [snocGen, CechGen.diffAt, eq_rec_eq_degCast, cdga_d_degCast])
              (fun t => by simp [snocGen, CechGen.diffAt, Fin.castSucc_ne_last,
                eq_rec_eq_degCast]) j) u) z
  have ha : ∀ n r z, e n ((dgTensorChain g (cechDGMod g m)).act n r z) =
      (dgModChain (cechDGMod g (m + 1))).act n r (e n z) := fun n r z =>
    LinearMap.congr_fun (dgt_hom_ext
      (f₁ := (e n).toLinearMap.comp ((dgTensorChain g (cechDGMod g m)).act n r))
      (f₂ := ((dgModChain (cechDGMod g (m + 1))).act n r).comp (e n).toLinearMap)
      fun p q h u b => by
      let lhsU : CechSpace g m p →ₗ[ℚ] CechSpace g (m + 1) n :=
        { toFun := fun v => e n ((dgTensorChain g (cechDGMod g m)).act n r
            (mkDGT g (cechDGMod g m) p q n h v b))
          map_add' := fun v₁ v₂ => by rw [mkDGT_add_left, map_add, map_add]
          map_smul' := fun c v => by rw [mkDGT_smul_left, map_smul, map_smul]; rfl }
      let rhsU : CechSpace g m p →ₗ[ℚ] CechSpace g (m + 1) n :=
        { toFun := fun v => (dgModChain (cechDGMod g (m + 1))).act n r
            (e n (mkDGT g (cechDGMod g m) p q n h v b))
          map_add' := fun v₁ v₂ => by rw [mkDGT_add_left, map_add, map_add]
          map_smul' := fun c v => by rw [mkDGT_smul_left, map_smul, map_smul]; rfl }
      exact LinearMap.congr_fun (cech_hom_ext (f₁ := lhsU) (f₂ := rhsU) fun x => by
        dsimp only [lhsU, rhsU, LinearMap.coe_mk, AddHom.coe_mk]
        have hc : ∀ {u₁ u₂ : ℤ} (hu : u₁ = u₂) (w : CechGen B (m + 1) u₁),
            degCast ℚ (CechSpace g (m + 1)) hu (mkCech g w) =
              mkCech g ⟨w.degs, w.sum_eq.trans hu, w.vals⟩ := by
          intro u₁ u₂ hu w; cases hu; rfl
        have hlhs : e n ((dgTensorChain g (cechDGMod g m)).act n r
            (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b)) =
            mkCech g (snocGen h x (act0 B q (g.f 0 r) b)) := by
          change cechSuccTo g m n (dgTensorActR g (cechDGMod g m) n r
            (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b)) = _
          simp only [dgTensorActR, liftDGT_mk, LinearMap.coe_mk, AddHom.coe_mk, cechSuccTo_mk]
        have hrhs0 : (dgModChain (cechDGMod g (m + 1))).act n r
            (e n (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b)) =
            degCast ℚ (CechSpace g (m + 1)) (zero_add n)
              (mkCech g (cechActGen g 0 r (snocGen h x b).degs
                (by rw [(snocGen h x b).sum_eq]) (snocGen h x b).vals 0)) := by
          change (dgModChain (cechDGMod g (m + 1))).act n r
            (cechSuccEquiv g m n (mkDGT g (cechDGMod g m) p q n h (mkCech g x) b)) = _
          rw [cechSuccEquiv_mk]
          exact congrArg (degCast ℚ (CechSpace g (m + 1)) (zero_add n))
            ((Submodule.liftQ_apply _ _ _).trans
              ((Finsupp.linearCombination_single (R := ℚ) ..).trans (one_smul _ _)))
        rw [hlhs]; erw [hrhs0]
        rw [hc]
        let y := snocGen h x b
        have hact := mkCech_act g 0 r y.degs (by rw [y.sum_eq, zero_add]) y.vals (Fin.last (m + 1))
        rw [koszulSign_zero_left, one_smul] at hact
        symm
        refine (show mkCech g _ = mkCech g (cechActGen g 0 r y.degs _ y.vals 0) from
          rfl).trans (hact.trans ?_)
        congr 1
        refine cechGen_ext (funext fun j => Fin.lastCases
          (by simp [y, snocGen, cechActGen])
          (fun t => by simp [y, snocGen, cechActGen, Fin.castSucc_ne_last]) j) fun j =>
          Fin.lastCases
            (by
              simp [y, snocGen, cechActGen, act0])
            (fun t => by simp [y, snocGen, cechActGen, Fin.castSucc_ne_last,
              eq_rec_eq_degCast]) j) u) z
  exact ⟨RChainMap.ofEquiv e hd ha, RChainMap.isQIso_ofEquiv e hd ha⟩

/-- Truncation `DGModHom` from `cechDGMod g m` to `discMod ((dgModChain (cechDGMod g m)).H 0)`. -/
noncomputable def cechTruncFun {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) (n : ℤ) :
    CechSpace g m n →ₗ[ℚ] (discMod ((dgModChain (cechDGMod g m)).H 0)).deg n :=
  match n with
  | Int.ofNat 0 =>
    let N := (dgModChain (cechDGMod g m)).H 0
    letI : Module ℚ N := Module.compHom N (algebraMap ℚ R)
    { toFun := fun z =>
        (Submodule.Quotient.mk (p := (dgModChain (cechDGMod g m)).bdrySub 0)
          ⟨z, cechSpace_neg_zero g m (by omega) _⟩ : N)
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => by
        refine congrArg (Submodule.Quotient.mk (p := (dgModChain (cechDGMod g m)).bdrySub 0))
          (Subtype.ext ?_)
        change c • z = degCast ℚ (CechSpace g m) (zero_add 0)
          ((cechDGMod g m).smulA 0 0 (algebraMap ℚ R c) z)
        have h1 : algebraMap ℚ R c = c • (AEx.one : R) := Algebra.algebraMap_eq_smul_one c
        rw [h1, map_smul ((cechDGMod g m).smulA 0 0), LinearMap.smul_apply, map_smul]
        exact congrArg (c • ·) ((cechDGMod g m).one_smulA 0 z).symm }
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

noncomputable def cechTruncHom {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ) :
    DGModHom (cechDGMod g m) (discMod ((dgModChain (cechDGMod g m)).H 0)) where
  f := cechTruncFun g m
  map_d n z := by
    by_cases hn1 : n = 1
    · subst hn1
      exact (Submodule.Quotient.mk_eq_zero ((dgModChain (cechDGMod g m)).bdrySub 0)).mpr ⟨z, rfl⟩
    · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
  map_smulA p q a z := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq; rfl
      · by_cases hq : q < 0
        · rw [cechSpace_neg_zero g m hq z]; simp
        · have hpneg : p < 0 := by omega
          have ha : a = 0 := @Subsingleton.elim _ (AEx.connective p hpneg) _ _
          rw [ha, map_zero ((cechDGMod g m).smulA p q),
            map_zero ((discMod ((dgModChain (cechDGMod g m)).H 0)).smulA p q)]
          simp
    · exact @Subsingleton.elim _ (discDeg_subsingleton h0) _ _

lemma cechTruncHom_isQIso {B : ConnCDGA ℚ} (g : Hom AEx B) (m : ℕ)
    (hpe : (dgModChain (cechDGMod g m)).PosExact) :
    (dgModHomChain (cechTruncHom g m)).IsQIso := by
  let N := (dgModChain (cechDGMod g m)).H 0
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · refine Quotient.inductionOn₂' q₁ q₂ (fun x y h => ?_) h
      rcases (Submodule.Quotient.eq _).mp h with ⟨w, hw⟩
      have h0 : (dgModChain (discMod N)).bdry 0 w = 0 := rfl
      have hsub : (Submodule.Quotient.mk (p := (dgModChain (cechDGMod g m)).bdrySub 0) x : N) -
          Submodule.Quotient.mk (p := (dgModChain (cechDGMod g m)).bdrySub 0) y = 0 :=
        hw.symm.trans h0
      exact sub_eq_zero.mp hsub
    · refine Quotient.inductionOn' q fun y => ?_
      obtain ⟨x, hx⟩ : ∃ x : LinearMap.ker ((dgModChain (cechDGMod g m)).d 0),
          Submodule.Quotient.mk (p := (dgModChain (cechDGMod g m)).bdrySub 0) x = (y.1 : N) :=
        Quotient.inductionOn' (y.1 : N) fun x => ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x,
        congrArg (Submodule.Quotient.mk (p := (dgModChain (discMod N)).bdrySub 0))
          (Subtype.ext hx)⟩
  · have h1 : Subsingleton ((dgModChain (discMod N)).H n) := by
      haveI : Subsingleton (discDeg N n) := discDeg_subsingleton hn0
      exact ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
        congrArg (Submodule.Quotient.mk (p := (dgModChain (discMod N)).bdrySub n))
          (Subtype.ext (Subsingleton.elim x.1 y.1))⟩
    have h2 : Subsingleton ((dgModChain (cechDGMod g m)).H n) := by
      refine ⟨fun a b => ?_⟩
      rw [← sub_eq_zero]
      exact Quotient.inductionOn' (a - b) fun x =>
        (Submodule.Quotient.mk_eq_zero ((dgModChain (cechDGMod g m)).bdrySub n)).mpr
          (hpe n hn0 x.1 x.2)
    exact ⟨fun _ _ _ => @Subsingleton.elim _ h2 _ _, fun y => ⟨0, @Subsingleton.elim _ h1 _ y⟩⟩

noncomputable def discModMapFun {N₁ N₂ : Type} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ →ₗ[R] N₂) (n : ℤ) :
    (discMod N₁).deg n →ₗ[ℚ] (discMod N₂).deg n :=
  match n with
  | Int.ofNat 0 =>
    letI : Module ℚ N₁ := Module.compHom N₁ (algebraMap ℚ R)
    letI : Module ℚ N₂ := Module.compHom N₂ (algebraMap ℚ R)
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun c (x : N₁) => e.map_smul (algebraMap ℚ R c) x }
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

noncomputable def discModMap {N₁ N₂ : Type} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ →ₗ[R] N₂) :
    DGModHom (discMod N₁) (discMod N₂) where
  f := discModMapFun e
  map_d _ _ := by simp
  map_smulA p q a x := by
    by_cases h0 : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        subst hp; subst hq
        exact e.map_smul (show R from a) (show N₁ from x)
      · by_cases hq : q = 0
        · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
        · have hx : x = 0 := @Subsingleton.elim _ (discDeg_subsingleton hq) _ _
          rw [hx, map_zero, map_zero, map_zero, map_zero]
    · exact @Subsingleton.elim _ (discDeg_subsingleton h0) _ _

noncomputable def cechFam (m : ℕ) : (Fin (m + 1) → Bool) → R :=
  fun f => ∏ i : Fin (m + 1), if f i then xR else yR

lemma ev0_cechFam (m : ℕ) (f : Fin (m + 1) → Bool) : ev0 (cechFam m f) = 0 := by
  unfold cechFam
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
  cases f 0 <;> simp

lemma cech_all_posExact {B' : ConnCDGA ℚ} {g : Hom AEx B'} {q : Hom B' BEx}
    (hqg : q.comp g = fEx) (hq : IsQuasiIso q) (hg : IsKFlat g) :
    ∀ m : ℕ, (dgModChain (cechDGMod g m)).PosExact ∧
      Nonempty ((dgModChain (cechDGMod g m)).H 0 ≃ₗ[R]
        ∀ f : Fin (m + 1) → Bool, Localization.Away (cechFam m f))
  | 0 => by
    let e0 := cech0Equiv g
    have hd : ∀ n z, e0 (n - 1) ((dgModChain (cechDGMod g 0)).d n z) =
        (cdgaChain g).d n (e0 n z) := fun n z =>
      LinearMap.congr_fun (cech_hom_ext
        (f₁ := (e0 (n - 1)).toLinearMap.comp ((dgModChain (cechDGMod g 0)).d n))
        (f₂ := ((cdgaChain g).d n).comp (e0 n).toLinearMap) fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [show (dgModChain (cechDGMod g 0)).d n (mkCech g x) = cechD g 0 n (mkCech g x) from rfl,
          cechD_mk, Fin.sum_univ_one]
        have hp0 : prefDeg x.degs 0 = 0 := Finset.sum_eq_zero fun j hj =>
          absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)
        rw [hp0, paritySign_zero, one_smul]
        change cech0Equiv g (n - 1) (mkCech g (x.diffAt 0)) =
          B'.d n (cech0Equiv g n (mkCech g x))
        rw [cech0Equiv_mk, cech0Equiv_mk]
        have htr : ∀ {a b c : ℤ} (h₁ : b = a) (h₂ : b = c) (u : B'.deg a),
            degCast ℚ B'.deg h₂ (h₁ ▸ u) = degCast ℚ B'.deg (h₁.symm.trans h₂) u := by
          intro a b c h₁ h₂ u; cases h₁; rfl
        dsimp only [CechGen.diffAt]
        simp only [↓reduceDIte, cdga_d_degCast]; rfl) z
    have ha : ∀ n r z, e0 n ((dgModChain (cechDGMod g 0)).act n r z) =
        (cdgaChain g).act n r (e0 n z) := fun n r z =>
      LinearMap.congr_fun (cech_hom_ext
        (f₁ := (e0 n).toLinearMap.comp ((dgModChain (cechDGMod g 0)).act n r))
        (f₂ := ((cdgaChain g).act n r).comp (e0 n).toLinearMap) fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hc : ∀ {u₁ u₂ : ℤ} (hu : u₁ = u₂) (w : CechGen B' 0 u₁),
            degCast ℚ (CechSpace g 0) hu (mkCech g w) =
              mkCech g ⟨w.degs, w.sum_eq.trans hu, w.vals⟩ := by
          intro u₁ u₂ hu w; cases hu; rfl
        have hact : ((dgModChain (cechDGMod g 0)).act n r) (mkCech g x) =
            degCast ℚ (CechSpace g 0) (zero_add n)
              (mkCech g (cechActGen g 0 r x.degs (by rw [x.sum_eq]) x.vals 0)) :=
          congrArg (degCast ℚ (CechSpace g 0) (zero_add n)) (cechSmul0_mk g 0 0 n r x)
        rw [hact]
        rw [hc]
        change cech0Equiv g n (mkCech g _) = act0 B' n (g.f 0 r) (cech0Equiv g n (mkCech g x))
        rw [cech0Equiv_mk, cech0Equiv_mk]
        dsimp only [cechActGen, act0]
        simp only [↓reduceDIte, eq_rec_eq_degCast]
        have hm : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂) (w : B'.deg a₁),
            HEq (B'.mul 0 a₂ (g.f 0 r) (degCast ℚ B'.deg ha w))
              (B'.mul 0 a₁ (g.f 0 r) w) := by
          intro a₁ a₂ ha w; cases ha; exact HEq.rfl
        exact eq_of_heq ((degCast_heq B'.deg _ _).trans
          ((degCast_heq B'.deg (zero_add n) _).trans (hm _ (x.vals 0))).symm)) z
    have h0q : (RChainMap.ofEquiv e0 hd ha).IsQIso := RChainMap.isQIso_ofEquiv e0 hd ha
    have hqM := q_chainMap_isQIso hqg hq
    have hpe_fEx : (cdgaChain fEx).PosExact := fun n hn x _ =>
      ⟨0, by rw [map_zero]; exact (@Subsingleton.elim _ (bex_subsingleton hn) _ _)⟩
    have hpe : (dgModChain (cechDGMod g 0)).PosExact :=
      (RChain.posExact_iff h0q).mpr ((RChain.posExact_iff hqM).mpr hpe_fEx)
    let subS : LinearMap.ker ((cdgaChain fEx).d 0) →ₗ[ℚ] S :=
      { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let descS : (cdgaChain fEx).H 0 →ₗ[ℚ] S :=
      Submodule.liftQ ((cdgaChain fEx).bdrySub 0) subS
        fun x hx => by
          rcases hx with ⟨w, hw⟩
          have hw0 : w = 0 := @Subsingleton.elim _ (bex_subsingleton (n := 0 + 1) (by omega)) _ _
          rw [hw0, map_zero] at hw
          exact hw.symm
    let eS : (cdgaChain fEx).H 0 ≃ₗ[R] S :=
      LinearEquiv.ofBijective
        { toFun := descS
          map_add' := descS.map_add
          map_smul' := fun r z => Quotient.inductionOn' z fun x =>
            let xs : S := x.1
            (degCast_self_cdga BEx (zero_add 0) (ιS r * xs)).trans
              (Prod.ext (Algebra.smul_def r xs.1) (Algebra.smul_def r xs.2)).symm }
        ⟨fun z₁ z₂ h => Quotient.inductionOn₂' z₁ z₂ (fun x y (h : (x.1 : S) = y.1) =>
            congrArg (Submodule.Quotient.mk (p := (cdgaChain fEx).bdrySub 0)) (Subtype.ext h)) h,
          fun s => ⟨Submodule.Quotient.mk (p := (cdgaChain fEx).bdrySub 0) ⟨s, rfl⟩, rfl⟩⟩
    let fTrue : Fin 1 → Bool := fun _ => true
    let fFalse : Fin 1 → Bool := fun _ => false
    have hcx : cechFam 0 fTrue = xR := by simp [cechFam, fTrue]
    have hcy : cechFam 0 fFalse = yR := by simp [cechFam, fFalse]
    haveI hLocX : IsLocalization.Away xR (Localization.Away (cechFam 0 fTrue)) :=
      hcx ▸ (inferInstance :
        IsLocalization.Away (cechFam 0 fTrue) (Localization.Away (cechFam 0 fTrue)))
    haveI hLocY : IsLocalization.Away yR (Localization.Away (cechFam 0 fFalse)) :=
      hcy ▸ (inferInstance :
        IsLocalization.Away (cechFam 0 fFalse) (Localization.Away (cechFam 0 fFalse)))
    let ex : Rx ≃ₗ[R] Localization.Away (cechFam 0 fTrue) :=
      (IsLocalization.algEquiv (Submonoid.powers xR) Rx
        (Localization.Away (cechFam 0 fTrue))).toLinearEquiv
    let ey : Ry ≃ₗ[R] Localization.Away (cechFam 0 fFalse) :=
      (IsLocalization.algEquiv (Submonoid.powers yR) Ry
        (Localization.Away (cechFam 0 fFalse))).toLinearEquiv
    let eFamTo : ∀ (f : Fin 1 → Bool), S →ₗ[R] Localization.Away (cechFam 0 f) := fun f =>
      Bool.rec (motive := fun b =>
          f 0 = b → S →ₗ[R] Localization.Away (cechFam 0 f))
        (fun h =>
          have hf : fFalse = f := funext fun i => by rw [Fin.eq_zero i]; exact h.symm
          (hf ▸ ey).comp (LinearMap.snd R Rx Ry))
        (fun h =>
          have hf : fTrue = f := funext fun i => by rw [Fin.eq_zero i]; exact h.symm
          (hf ▸ ex).comp (LinearMap.fst R Rx Ry))
        (f 0) rfl
    let eFam : S ≃ₗ[R] ∀ f : Fin 1 → Bool, Localization.Away (cechFam 0 f) :=
      { toFun := fun s f => eFamTo f s
        invFun := fun u => (ex.symm (u fTrue), ey.symm (u fFalse))
        left_inv := fun s => Prod.ext (ex.symm_apply_apply s.1) (ey.symm_apply_apply s.2)
        right_inv := fun u => funext fun f => by
          have hf : f = fun _ => f 0 := funext fun i => congrArg f (Fin.eq_zero i)
          cases h : f 0
          · have hf' : f = fFalse := hf.trans (funext fun _ => h)
            subst hf'; exact ey.apply_symm_apply (u fFalse)
          · have hf' : f = fTrue := hf.trans (funext fun _ => h)
            subst hf'; exact ex.apply_symm_apply (u fTrue)
        map_add' := fun s₁ s₂ => funext fun f => (eFamTo f).map_add s₁ s₂
        map_smul' := fun r s => funext fun f => (eFamTo f).map_smul r s }
    exact ⟨hpe, ⟨(RChainMap.equivH0 h0q).trans
      ((RChainMap.equivH0 hqM).trans (eS.trans eFam))⟩⟩
  | m + 1 => by
    rcases cech_all_posExact hqg hq hg m with ⟨hpe_m, ⟨eH_m⟩⟩
    let ι := Fin (m + 1) → Bool
    let F : ι → DGMod AEx := fun f => discMod (Localization.Away (cechFam m f))
    have htr : (dgModHomChain (cechTruncHom g m)).IsQIso := cechTruncHom_isQIso g m hpe_m
    have hTtr : (dgTensorMap g (cechTruncHom g m)).IsQIso :=
      kflat_preserves_qiso hg (cechTruncHom g m) htr
    let eMod : DGModHom (discMod ((dgModChain (cechDGMod g m)).H 0))
        (discMod (∀ f : ι, Localization.Away (cechFam m f))) := discModMap eH_m.toLinearMap
    let eModInv : DGModHom (discMod (∀ f : ι, Localization.Away (cechFam m f)))
        (discMod ((dgModChain (cechDGMod g m)).H 0)) := discModMap eH_m.symm.toLinearMap
    have heMod : (dgTensorMap g eMod).IsQIso := fun n =>
      Function.bijective_iff_has_inverse.mpr
        ⟨(dgTensorMap g eModInv).mapH n,
          fun z => Quotient.inductionOn' z fun x =>
            congrArg Submodule.Quotient.mk (Subtype.ext
              (LinearMap.congr_fun (dgt_hom_ext
                (f₁ := (dgTensorMapFun g eModInv n).comp (dgTensorMapFun g eMod n))
                (f₂ := LinearMap.id) fun p r h u b => by
                match p with
                | 0 => simp [eMod, eModInv, discModMap, discModMapFun]
                | (_ + 1 : ℕ) =>
                  rw [Subsingleton.elim u 0]; simp [mkDGT_zero_left]
                | Int.negSucc t =>
                  rw [Subsingleton.elim u 0]; simp [mkDGT_zero_left]) x.1)),
          fun z => Quotient.inductionOn' z fun x =>
            congrArg Submodule.Quotient.mk (Subtype.ext
              (LinearMap.congr_fun (dgt_hom_ext
                (f₁ := (dgTensorMapFun g eMod n).comp (dgTensorMapFun g eModInv n))
                (f₂ := LinearMap.id) fun p r h u b => by
                match p with
                | 0 => simp [eMod, eModInv, discModMap, discModMapFun]
                | (_ + 1 : ℕ) =>
                  rw [Subsingleton.elim u 0]; simp [mkDGT_zero_left]
                | Int.negSucc t =>
                  rw [Subsingleton.elim u 0]; simp [mkDGT_zero_left]) x.1))⟩
    let toPi : DGModHom (discMod (∀ f : ι, Localization.Away (cechFam m f))) (piDGMod F) :=
      { f := fun n => match n with
          | Int.ofNat 0 =>
            letI : Module ℚ (∀ f : ι, Localization.Away (cechFam m f)) :=
              Module.compHom _ (algebraMap ℚ R)
            letI : ∀ f : ι, Module ℚ (Localization.Away (cechFam m f)) :=
              fun _ => Module.compHom _ (algebraMap ℚ R)
            { toFun := fun u f => u f
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          | (_ + 1 : ℕ) => 0
          | Int.negSucc t => 0
        map_d := fun n x => by
          have hd0 : (discMod (∀ f : ι, Localization.Away (cechFam m f))).d n x = 0 := rfl
          rw [hd0, map_zero]; rfl
        map_smulA := fun p r a x => by
          by_cases h0 : p + r = 0
          · by_cases hp : p = 0
            · have hr : r = 0 := by omega
              subst hp; subst hr; rfl
            · by_cases hr : r = 0
              · exact funext fun _ => @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
              · have hx : x = 0 := @Subsingleton.elim _ (discDeg_subsingleton hr) _ _
                rw [hx, map_zero, map_zero, map_zero, map_zero]
          · exact funext fun _ => @Subsingleton.elim _ (discDeg_subsingleton h0) _ _ }
    let fromPi : DGModHom (piDGMod F) (discMod (∀ f : ι, Localization.Away (cechFam m f))) :=
      { f := fun n => match n with
          | Int.ofNat 0 =>
            letI : Module ℚ (∀ f : ι, Localization.Away (cechFam m f)) :=
              Module.compHom _ (algebraMap ℚ R)
            letI : ∀ f : ι, Module ℚ (Localization.Away (cechFam m f)) :=
              fun _ => Module.compHom _ (algebraMap ℚ R)
            { toFun := fun u f => u f
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          | (_ + 1 : ℕ) => 0
          | Int.negSucc t => 0
        map_d := fun n x => by
          have hd0 : (piDGMod F).d n x = 0 := funext fun _ => rfl
          rw [hd0, map_zero]; rfl
        map_smulA := fun p r a x => by
          by_cases h0 : p + r = 0
          · by_cases hp : p = 0
            · have hr : r = 0 := by omega
              subst hp; subst hr; rfl
            · by_cases hr : r = 0
              · exact @Subsingleton.elim _ (discDeg_subsingleton (by omega)) _ _
              · have hx : x = 0 := funext fun _ =>
                  @Subsingleton.elim _ (discDeg_subsingleton hr) _ _
                rw [hx, map_zero, map_zero, map_zero, map_zero]
          · exact @Subsingleton.elim _ (discDeg_subsingleton h0) _ _ }
    have htoPi : (dgTensorMap g toPi).IsQIso := fun n =>
      Function.bijective_iff_has_inverse.mpr
        ⟨(dgTensorMap g fromPi).mapH n,
          fun z => Quotient.inductionOn' z fun x =>
            congrArg (Submodule.Quotient.mk (p := (dgTensorChain g _).bdrySub n)) (Subtype.ext
              (LinearMap.congr_fun (dgt_hom_ext
                (f₁ := ((dgTensorMap g fromPi).f n).comp ((dgTensorMap g toPi).f n))
                (f₂ := LinearMap.id) fun p r h u b => by
                simp only [LinearMap.comp_apply, LinearMap.id_apply, dgTensorMap]
                rw [dgTensorMapFun_mk, dgTensorMapFun_mk]
                match p with
                | Int.ofNat 0 => rfl
                | (_ + 1 : ℕ) =>
                  have hu : u = 0 := Subsingleton.elim _ _
                  rw [hu]
                | Int.negSucc t =>
                  have hu : u = 0 := Subsingleton.elim _ _
                  rw [hu]) x.1)),
          fun z => Quotient.inductionOn' z fun x =>
            congrArg (Submodule.Quotient.mk (p := (dgTensorChain g (piDGMod F)).bdrySub n))
              (Subtype.ext (LinearMap.congr_fun (dgt_hom_ext
                (f₁ := ((dgTensorMap g toPi).f n).comp ((dgTensorMap g fromPi).f n))
                (f₂ := LinearMap.id) fun p r h u b => by
                simp only [LinearMap.comp_apply, LinearMap.id_apply, dgTensorMap]
                rw [dgTensorMapFun_mk, dgTensorMapFun_mk]
                match p with
                | Int.ofNat 0 => rfl
                | (_ + 1 : ℕ) =>
                  have hu : u = 0 := funext fun _ => Subsingleton.elim _ _
                  rw [hu]; rfl
                | Int.negSucc t =>
                  have hu : u = 0 := funext fun _ => Subsingleton.elim _ _
                  rw [hu]; rfl) x.1))⟩
    have hPi := dgTensorPiMap_isQIso g F
    rcases cechSuccEquiv_chainMap_isQIso g m with ⟨φS, hφS⟩
    have hcomp := fun f : ι => dgTensor_discLoc_homology hqg hq hg (cechFam m f) (ev0_cechFam m f)
    have hpePi : (piRChain fun f : ι => dgTensorChain g (F f)).PosExact :=
      piRChain_posExact fun f => (hcomp f).1
    have hpe : (dgModChain (cechDGMod g (m + 1))).PosExact :=
      (RChain.posExact_iff hφS).mp ((RChain.posExact_iff hTtr).mpr
        ((RChain.posExact_iff heMod).mpr ((RChain.posExact_iff htoPi).mpr
          ((RChain.posExact_iff hPi).mpr hpePi))))
    let ef : ∀ f : ι, (dgTensorChain g (F f)).H 0 ≃ₗ[R]
        (Localization.Away (cechFam m f * xR) × Localization.Away (cechFam m f * yR)) :=
      fun f => Classical.choice (hcomp f).2
    let locEq : ∀ {s₁ s₂ : R}, s₁ = s₂ → (Localization.Away s₁ ≃ₗ[R] Localization.Away s₂) :=
      fun {s₁ s₂} h => h ▸ LinearEquiv.refl R (Localization.Away s₁)
    have hloc_symm : ∀ {s₁ s₂ : R} (h₁ : s₁ = s₂) (h₂ : s₂ = s₁) (x : Localization.Away s₁),
        locEq h₂ (locEq h₁ x) = x := by
      intro s₁ s₂ h₁ h₂ x; subst h₁; rfl
    have hcfT : ∀ (f' : Fin (m + 2) → Bool), f' (Fin.last (m + 1)) = true →
        cechFam m (fun i => f' i.castSucc) * xR = cechFam (m + 1) f' := fun f' h => by
      symm; unfold cechFam; rw [Fin.prod_univ_castSucc, h]; simp
    have hcfF : ∀ (f' : Fin (m + 2) → Bool), f' (Fin.last (m + 1)) = false →
        cechFam m (fun i => f' i.castSucc) * yR = cechFam (m + 1) f' := fun f' h => by
      symm; unfold cechFam; rw [Fin.prod_univ_castSucc, h]; simp
    let toFn : (∀ f : ι, Localization.Away (cechFam m f * xR) ×
        Localization.Away (cechFam m f * yR)) →
        (∀ f' : Fin (m + 2) → Bool, Localization.Away (cechFam (m + 1) f')) := fun u f' =>
      if h : f' (Fin.last (m + 1)) = true then
        locEq (hcfT f' h) (u (fun i => f' i.castSucc)).1
      else
        locEq (hcfF f' (Bool.eq_false_iff.mpr h)) (u (fun i => f' i.castSucc)).2
    let reindex : (∀ f : ι, Localization.Away (cechFam m f * xR) ×
        Localization.Away (cechFam m f * yR)) ≃ₗ[R]
        (∀ f' : Fin (m + 2) → Bool, Localization.Away (cechFam (m + 1) f')) :=
      { toFun := toFn
        invFun := fun v f =>
          (locEq (by unfold cechFam; rw [Fin.prod_univ_castSucc]; simp) (v (Fin.snoc f true)),
           locEq (by unfold cechFam; rw [Fin.prod_univ_castSucc]; simp) (v (Fin.snoc f false)))
        left_inv := fun u => funext fun f => by
          have hs : ∀ b : Bool, (fun i : Fin (m + 1) =>
              (Fin.snoc (α := fun _ => Bool) f b) i.castSucc) = f :=
            fun b => funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) b f i
          have hl : ∀ b : Bool, (Fin.snoc (α := fun _ => Bool) f b) (Fin.last (m + 1)) = b :=
            fun b => Fin.snoc_last (α := fun _ => Bool) b f
          refine Prod.ext ?_ ?_
          · dsimp only [toFn]
            rw [dif_pos (hl true)]
            have : ∀ (f₁ : ι) (hf : f₁ = f) (h₁ : cechFam m f₁ * xR =
                  cechFam (m + 1) (Fin.snoc f true))
                (h₂ : cechFam (m + 1) (Fin.snoc f true) = cechFam m f * xR),
                locEq h₂ (locEq h₁ (u f₁).1) = (u f).1 := by
              rintro _ rfl h₁ h₂; exact hloc_symm h₁ h₂ _
            exact this _ (hs true) _ _
          · dsimp only [toFn]
            rw [dif_neg (by rw [hl false]; exact Bool.false_ne_true)]
            have : ∀ (f₁ : ι) (hf : f₁ = f) (h₁ : cechFam m f₁ * yR =
                  cechFam (m + 1) (Fin.snoc f false))
                (h₂ : cechFam (m + 1) (Fin.snoc f false) = cechFam m f * yR),
                locEq h₂ (locEq h₁ (u f₁).2) = (u f).2 := by
              rintro _ rfl h₁ h₂; exact hloc_symm h₁ h₂ _
            exact this _ (hs false) _ _
        right_inv := fun v => funext fun f' => by
          dsimp only [toFn]
          have hsn : ∀ (b : Bool), f' (Fin.last (m + 1)) = b →
              Fin.snoc (α := fun _ => Bool) (fun i => f' i.castSucc) b = f' :=
            fun b hb => funext fun j => Fin.lastCases
              ((Fin.snoc_last (α := fun _ => Bool) b _).trans hb.symm)
              (fun i => Fin.snoc_castSucc (α := fun _ => Bool) b _ i) j
          have htr : ∀ (f₁ : Fin (m + 2) → Bool) (hf : f₁ = f') (s : R)
              (h₁ : cechFam (m + 1) f₁ = s) (h₂ : s = cechFam (m + 1) f'),
              locEq h₂ (locEq h₁ (v f₁)) = v f' := by
            rintro _ rfl s h₁ h₂; exact hloc_symm h₁ h₂ _
          by_cases h : f' (Fin.last (m + 1)) = true
          · rw [dif_pos h]; exact htr _ (hsn true h) _ _ _
          · rw [dif_neg h]; exact htr _ (hsn false (Bool.eq_false_iff.mpr h)) _ _ _
        map_add' := fun u₁ u₂ => funext fun f' => by
          change toFn (u₁ + u₂) f' = toFn u₁ f' + toFn u₂ f'
          dsimp only [toFn]
          by_cases h : f' (Fin.last (m + 1)) = true
          · simp only [dif_pos h]; exact map_add _ _ _
          · simp only [dif_neg h]; exact map_add _ _ _
        map_smul' := fun r u => funext fun f' => by
          change toFn (r • u) f' = r • toFn u f'
          dsimp only [toFn]
          by_cases h : f' (Fin.last (m + 1)) = true
          · simp only [dif_pos h]; exact map_smul _ _ _
          · simp only [dif_neg h]; exact map_smul _ _ _ }
    let eH : (dgModChain (cechDGMod g (m + 1))).H 0 ≃ₗ[R]
        ∀ f' : Fin (m + 2) → Bool, Localization.Away (cechFam (m + 1) f') :=
      (RChainMap.equivH0 hφS).symm.trans ((RChainMap.equivH0 hTtr).trans
        ((RChainMap.equivH0 heMod).trans ((RChainMap.equivH0 htoPi).trans
          ((RChainMap.equivH0 hPi).trans ((piRChain_H0Equiv _).trans
            ((LinearEquiv.piCongrRight ef).trans reindex))))))
    exact ⟨hpe, ⟨eH⟩⟩

lemma not_isEffectiveMono_fEx : ¬ IsEffectiveMono fEx := by
  rintro ⟨B', g, q, hqg, hq, hg, hTot⟩
  have hex : ∀ (p : ℕ) (n : ℤ), n ≠ 0 → ∀ z : CechSpace g p n,
      cechD g p n z = 0 →
      ∃ w : CechSpace g p (n + 1),
        degCast ℚ (CechSpace g p) (add_sub_cancel_right n 1) (cechD g p (n + 1) w) = z :=
    fun p n hn z hz => (cech_all_posExact hqg hq hg p).1 n hn z hz
  have hd_cast : ∀ (p : ℕ) {a b : ℤ} (hab : a = b) (z : CechSpace g p a),
      cechD g p b (degCast ℚ (CechSpace g p) hab z) =
        degCast ℚ (CechSpace g p) (congrArg (· - 1) hab) (cechD g p a z) := by
    intro p a b hab z; cases hab; rfl
  have hh_cast : ∀ (p : ℕ) {a b : ℤ} (hab : a = b) (z : CechSpace g p a),
      cechHoriz g p b (degCast ℚ (CechSpace g p) hab z) =
        degCast ℚ (CechSpace g (p + 1)) hab (cechHoriz g p a z) := by
    intro p a b hab z; cases hab; rfl
  let e₁ : AEx.deg 1 := (1 : ℚ)
  let y₀ : CechSpace g 0 ((1 : ℤ) + (0 : ℤ)) := totAug g 1 e₁ 0
  let g₀ : CechGen B' 0 ((1 : ℤ) + (0 : ℤ)) :=
    ⟨fun _ => (1 : ℤ) + 0, (Finset.sum_const _).trans (one_nsmul _),
      fun _ => degCast ℚ B'.deg (add_zero (1 : ℤ)).symm (g.f 1 e₁)⟩
  have hy₀_cyc : cechD g 0 ((1 : ℤ) + (0 : ℤ)) y₀ = 0 := by
    change cechD g 0 (1 + 0) (mkCech g g₀) = 0
    rw [cechD_mk, Fin.sum_univ_one]
    have h0 : mkCech g (g₀.diffAt 0) = 0 := by
      refine mkCech_eq_zero_of_val_zero g _ 0 ?_
      have hde : B'.d 1 (g.f 1 e₁) = 0 := by
        rw [← g.map_d]; exact (g.f _).map_zero
      dsimp only [g₀, CechGen.diffAt]
      simp only [↓reduceDIte, cdga_d_degCast, hde, map_zero]; rfl
    rw [h0, smul_zero]
  have hy₀_hor : cechHoriz g 0 ((1 : ℤ) + (0 : ℤ)) y₀ = 0 := by
    change (∑ l : Fin 2, paritySign ℚ (l : ℤ) • cechCoface g 0 (1 + 0) l (mkCech g g₀)) = 0
    rw [Fin.sum_univ_two, show ((0 : Fin 2) : ℤ) = 0 from rfl,
      show ((1 : Fin 2) : ℤ) = 1 from rfl,
      paritySign_zero, paritySign_one, one_smul, neg_one_smul, cechCoface_mk, cechCoface_mk]
    let d₀ : Fin 2 → ℤ := fun _ => 0
    let v : ∀ j, B'.deg (d₀ j) := fun _ => B'.one
    have hs : (1 : ℤ) + ∑ j, d₀ j = 1 + 0 := by simp [d₀]
    have hact := mkCech_act g 1 e₁ d₀ hs v 1
    have hp : prefDeg d₀ 1 = 0 := by simp [prefDeg, d₀]
    rw [hp, koszulSign_zero_right, one_smul] at hact
    have hc0 : (⟨fun _ => (1 : ℤ) + 0, (Finset.sum_const _).trans (one_nsmul _),
        fun _ => degCast ℚ B'.deg (add_zero (1 : ℤ)).symm (g.f 1 e₁)⟩ :
          CechGen B' 0 (1 + 0)).cofaceAt 0 = cechActGen g 1 e₁ d₀ hs v 1 := by
      refine cechGen_ext (funext fun j => by fin_cases j <;> rfl) fun j => by
        fin_cases j
        · exact HEq.rfl
        · have h1 := (B'.mul_one 1 (g.f 1 e₁)).symm
          dsimp only [CechGen.cofaceAt, cechActGen, v, d₀]
          simp only [Fin.insertNth_apply_succAbove, ↓reduceDIte, eq_rec_eq_degCast, degCast_trans]
          exact (degCast_heq B'.deg _ _).trans
            ((heq_of_eq h1).trans ((degCast_heq B'.deg _ _).trans HEq.rfl))
    have hc1 : (⟨fun _ => (1 : ℤ) + 0, (Finset.sum_const _).trans (one_nsmul _),
        fun _ => degCast ℚ B'.deg (add_zero (1 : ℤ)).symm (g.f 1 e₁)⟩ :
          CechGen B' 0 (1 + 0)).cofaceAt 1 = cechActGen g 1 e₁ d₀ hs v 0 := by
      refine cechGen_ext (funext fun j => by fin_cases j <;> rfl) fun j => by
        fin_cases j
        · have h1 := (B'.mul_one 1 (g.f 1 e₁)).symm
          dsimp only [CechGen.cofaceAt, cechActGen, v, d₀]
          simp only [Fin.insertNth_apply_succAbove, ↓reduceDIte, eq_rec_eq_degCast, degCast_trans]
          exact (degCast_heq B'.deg _ _).trans
            ((heq_of_eq h1).trans ((degCast_heq B'.deg _ _).trans HEq.rfl))
        · exact HEq.rfl
    rw [hc0, hc1, hact, add_neg_cancel]
  rcases hex 0 (1 + 0) (by omega) y₀ hy₀_cyc with ⟨w₀', hw₀'⟩
  let w₀ : CechSpace g 0 ((1 : ℤ) + 1 + (0 : ℤ)) := degCast ℚ (CechSpace g 0) (by omega) w₀'
  have hw₀ : degCast ℚ (CechSpace g 0) (by omega) (cechD g 0 (1 + 1 + (0 : ℤ)) w₀) = y₀ := by
    dsimp only [w₀]; rw [hd_cast, degCast_trans]; exact hw₀'
  have hw1_cyc : cechD g 1 ((1 : ℤ) + 1 + (0 : ℤ)) (cechHoriz g 0 (1 + 1 + (0 : ℤ)) w₀) = 0 := by
    rw [cechD_horiz]
    have : cechD g 0 (1 + 1 + (0 : ℤ)) w₀ = degCast ℚ (CechSpace g 0) (by omega) y₀ := by
      rw [← hw₀, degCast_trans, degCast_rfl]
    rw [this, hh_cast, hy₀_hor, map_zero]
  rcases hex 1 (1 + 1 + (0 : ℤ)) (by omega) _ hw1_cyc with ⟨w₁', hw₁'⟩
  let w₁ : CechSpace g 1 ((1 : ℤ) + 1 + ((1 : ℕ) : ℤ)) :=
    degCast ℚ (CechSpace g 1) (by omega) w₁'
  have hw₁ : paritySign ℚ ((1 : ℕ) : ℤ) •
      degCast ℚ (CechSpace g 1) (add_sub_right_comm ((1 : ℤ) + 1) ((1 : ℕ) : ℤ) 1)
        (cechD g 1 (1 + 1 + ((1 : ℕ) : ℤ)) w₁) +
      degCast ℚ (CechSpace g 1) (by omega) (cechHoriz g 0 (1 + 1 + (0 : ℤ)) w₀) = 0 := by
    have hd1 : degCast ℚ (CechSpace g 1) (add_sub_right_comm ((1 : ℤ) + 1) ((1 : ℕ) : ℤ) 1)
          (cechD g 1 (1 + 1 + ((1 : ℕ) : ℤ)) w₁) =
        degCast ℚ (CechSpace g 1) (by omega) (cechHoriz g 0 (1 + 1 + (0 : ℤ)) w₀) := by
      dsimp only [w₁]; rw [hd_cast, degCast_trans, ← hw₁', degCast_trans]
    have hps1 : paritySign ℚ ((1 : ℕ) : ℤ) = -1 := paritySign_one
    rw [hd1, hps1, neg_one_smul, neg_add_cancel]
  have hw₁_next : cechD g 2 ((1 : ℤ) + 1 + ((1 : ℕ) : ℤ))
      (cechHoriz g 1 ((1 : ℤ) + 1 + ((1 : ℕ) : ℤ)) w₁) = 0 := by
    rw [cechD_horiz]
    have hd1 : cechD g 1 ((1 : ℤ) + 1 + ((1 : ℕ) : ℤ)) w₁ =
        degCast ℚ (CechSpace g 1) (by omega) (cechHoriz g 0 (1 + 1 + (0 : ℤ)) w₀) := by
      dsimp only [w₁]; rw [hd_cast, ← hw₁', degCast_trans]
    rw [hd1, hh_cast, cechHoriz_sq, map_zero]
  let hseq : ∀ r : ℕ,
      { u : CechSpace g (r + 1) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) //
        cechD g (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ))
          (cechHoriz g (r + 1) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) u) = 0 } := fun r =>
    Nat.rec ⟨w₁, hw₁_next⟩
      (fun r prev =>
        let target : CechSpace g (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) :=
          -(paritySign ℚ ((r + 2 : ℕ) : ℤ) •
            cechHoriz g (r + 1) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) prev.1)
        have ht : cechD g (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) target = 0 := by
          dsimp only [target]; rw [map_neg, map_smul, prev.2, smul_zero, neg_zero]
        let hch := hex (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) (by omega) target ht
        let u' : CechSpace g (r + 2) ((1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ)) :=
          degCast ℚ (CechSpace g (r + 2)) (by omega) (Classical.choose hch)
        ⟨u', by
          have hdu' : cechD g (r + 2) ((1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ)) u' =
              degCast ℚ (CechSpace g (r + 2)) (by omega) target := by
            have hcs := Classical.choose_spec hch
            dsimp only [u']; rw [hd_cast]
            have h1 := congrArg (degCast ℚ (CechSpace g (r + 2))
              (show (1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ) =
                (1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ) - 1 by omega)) hcs
            rw [degCast_trans] at h1; exact h1
          rw [cechD_horiz, hdu', hh_cast]
          dsimp only [target]
          rw [map_neg, map_smul, cechHoriz_sq, smul_zero, neg_zero, map_zero]⟩) r
  let w : TotSpace g ((1 : ℤ) + 1) := fun p =>
    match p with
    | 0 => w₀
    | r + 1 => (hseq r).1
  have htot : totBdry g 1 w = totAug g 1 e₁ := by
    have htp : ∀ {a b : ℤ} (hab : a = b) (t : TotSpace g a) (p : ℕ),
        degCast ℚ (TotSpace g) hab t p =
          degCast ℚ (CechSpace g p) (congrArg (· + (p : ℤ)) hab) (t p) := by
      intro a b hab t p; cases hab; rfl
    refine funext fun p => ?_
    change degCast ℚ (TotSpace g) (add_sub_cancel_right (1 : ℤ) 1) (totD g ((1 : ℤ) + 1) w) p =
      totAug g 1 e₁ p
    rw [htp]
    match p with
    | 0 =>
      change degCast ℚ (CechSpace g 0) (by omega)
        (degCast ℚ (CechSpace g 0) (by omega) (cechD g 0 ((1 : ℤ) + 1 + (0 : ℤ)) w₀)) = _
      rw [degCast_trans]; exact hw₀
    | 1 =>
      change degCast ℚ (CechSpace g 1) _
        (paritySign ℚ ((1 : ℕ) : ℤ) •
          degCast ℚ (CechSpace g 1) _ (cechD g 1 ((1 : ℤ) + 1 + ((1 : ℕ) : ℤ)) w₁) +
          degCast ℚ (CechSpace g 1) _ (cechHoriz g 0 ((1 : ℤ) + 1 + (0 : ℤ)) w₀)) = 0
      rw [map_add, map_smul, degCast_trans, degCast_trans]
      exact hw₁
    | r + 2 =>
      change degCast ℚ (CechSpace g (r + 2)) _
        (paritySign ℚ ((r + 2 : ℕ) : ℤ) •
          degCast ℚ (CechSpace g (r + 2)) _
            (cechD g (r + 2) ((1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ)) (hseq (r + 1)).1) +
          degCast ℚ (CechSpace g (r + 2)) _
            (cechHoriz g (r + 1) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) (hseq r).1)) = 0
      rw [map_add, map_smul, degCast_trans, degCast_trans]
      let prev := hseq r
      let target : CechSpace g (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) :=
        -(paritySign ℚ ((r + 2 : ℕ) : ℤ) •
          cechHoriz g (r + 1) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) prev.1)
      have ht : cechD g (r + 2) _ target = 0 := by
        dsimp only [target]; rw [map_neg, map_smul, prev.2, smul_zero, neg_zero]
      have hch := hex (r + 2) ((1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ)) (by omega) target ht
      have hdu : cechD g (r + 2) ((1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ)) (hseq (r + 1)).1 =
          degCast ℚ (CechSpace g (r + 2)) (by omega) target := by
        change cechD g (r + 2) _ (degCast ℚ (CechSpace g (r + 2)) _ (Classical.choose hch)) = _
        rw [hd_cast]
        have h1 := congrArg (degCast ℚ (CechSpace g (r + 2))
          (show (1 : ℤ) + 1 + ((r + 1 : ℕ) : ℤ) = (1 : ℤ) + 1 + ((r + 2 : ℕ) : ℤ) - 1 by omega))
          (Classical.choose_spec hch)
        rw [degCast_trans] at h1; exact h1
      rw [hdu, degCast_trans]
      dsimp only [target]
      rw [map_neg, map_smul, smul_neg, paritySign_smul_self, neg_add_cancel]
  have hmem : e₁ ∈ LinearMap.range (AEx.bdry (1 : ℕ)) :=
    (hTot 1).1 ⟨e₁, rfl⟩ ⟨w, htot⟩
  rcases hmem with ⟨u, hu⟩
  have h0 : AEx.bdry (1 : ℕ) u = 0 := rfl
  have h10 : (1 : ℚ) = 0 := hu.symm.trans h0
  exact one_ne_zero h10

end Mo490993Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490993.main) := by
  intro h
  exact Mo490993Disproof.not_isEffectiveMono_fEx
    ((h ℚ Mo490993Disproof.AEx Mo490993Disproof.BEx Mo490993Disproof.fEx
      Mo490993Disproof.isEtale_fEx).mpr Mo490993Disproof.isEffectiveMonoCommAlg_pi0_fEx)
