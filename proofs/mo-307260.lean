import OMAStatements.S_mo_307260
import Mathlib

namespace OMA.P_mo_307260

open OMA.S_mo_307260

abbrev form3 {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (F : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (X (σ 0) * F (σ 1) (σ 2)).trace

abbrev tri3 {n : ℕ} (X Y Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (X (σ 0) * Y (σ 1) * Z (σ 2)).trace

lemma cyc_tr3 {n : ℕ} (X Y Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    tri3 X Y Z = tri3 Y Z X := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc : Equiv.Perm.sign c = 1 := by decide
  refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hc, mul_one]
  rw [show c 0 = 1 by decide, show c 1 = 2 by decide, show c 2 = 0 by decide]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (X (σ 0))]

lemma swap12_tr3 {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (F : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (X (σ 0) * F (σ 2) (σ 1)).trace) =
    -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (X (σ 0) * F (σ 1) (σ 2)).trace) := by
  let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsw : Equiv.Perm.sign sw = -1 := by decide
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hsw, mul_neg, mul_one,
    Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
  rw [show sw 0 = 0 by decide, show sw 1 = 2 by decide, show sw 2 = 1 by decide]

lemma skew_d_sum {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (F : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    2 * (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (X (σ 0) * F (σ 1) (σ 2)).trace) =
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (X (σ 0) * (F (σ 1) (σ 2) - F (σ 2) (σ 1))).trace := by
  simp only [mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib, swap12_tr3 X F]
  ring

lemma form3_of_skew {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (F G : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (h : ∀ i j, F i j - F j i = G i j - G j i) (hc : form3 X G = c) :
    form3 X F = c := by
  have h1 := skew_d_sum X F
  have h2 := skew_d_sum X G
  have hEq : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (X (σ 0) * (F (σ 1) (σ 2) - F (σ 2) (σ 1))).trace =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (X (σ 0) * (G (σ 1) (σ 2) - G (σ 2) (σ 1))).trace :=
    Finset.sum_congr rfl fun σ _ => by rw [h (σ 1) (σ 2)]
  change 2 * form3 X F = _ at h1
  change 2 * form3 X G = _ at h2
  rw [hc] at h2
  linear_combination (h1 + hEq - h2) / 2

lemma form3_mul_eq_tri3 {n : ℕ} (X Y Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    form3 X (fun i j => Y i * Z j) = tri3 X Y Z := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_assoc]

lemma dtheta_B_eq {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hmc : ∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) :
    form3 B Dθ = -tri3 θ θ B := by
  refine form3_of_skew B Dθ (fun i j => -(θ i * θ j)) (-tri3 θ θ B) (fun i j => by
    rw [hmc i j]; abel) ?_
  have hneg : form3 B (fun i j => -(θ i * θ j)) = -form3 B (fun i j => θ i * θ j) := by
    simp only [form3, mul_neg, Matrix.trace_neg, mul_neg, Finset.sum_neg_distrib]
  rw [hneg, form3_mul_eq_tri3, cyc_tr3 B θ θ]

lemma dtheta_T_eq {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hmc : ∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) :
    form3 θ Dθ = -wzw3 θ := by
  refine form3_of_skew θ Dθ (fun i j => -(θ i * θ j)) (-wzw3 θ) (fun i j => by
    rw [hmc i j]; abel) ?_
  have hneg : form3 θ (fun i j => -(θ i * θ j)) = -form3 θ (fun i j => θ i * θ j) := by
    simp only [form3, mul_neg, Matrix.trace_neg, mul_neg, Finset.sum_neg_distrib]
  rw [hneg, form3_mul_eq_tri3]; rfl

lemma dB_T_eq {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (DB DAu : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hBdiff : ∀ i j, DB i j - DB j i =
      (DAu i j - DAu j i) - θ i * B j + θ j * B i + B j * θ i - B i * θ j) :
    form3 θ DB = form3 θ DAu - 2 * tri3 θ θ B := by
  refine form3_of_skew θ DB (fun i j => DAu i j - θ i * B j - B i * θ j)
    (form3 θ DAu - 2 * tri3 θ θ B) (fun i j => by
      rw [hBdiff i j]; abel) ?_
  have hsplit : form3 θ (fun i j => DAu i j - θ i * B j - B i * θ j) =
      form3 θ DAu - form3 θ (fun i j => θ i * B j) - form3 θ (fun i j => B i * θ j) := by
    simp only [form3, mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib]
  rw [hsplit, form3_mul_eq_tri3, form3_mul_eq_tri3, cyc_tr3 θ B θ, cyc_tr3 B θ θ]
  ring

lemma dB_B_eq {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (DB DAu : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hBdiff : ∀ i j, DB i j - DB j i =
      (DAu i j - DAu j i) - θ i * B j + θ j * B i + B j * θ i - B i * θ j) :
    form3 B DB = form3 B DAu - 2 * tri3 θ B B := by
  refine form3_of_skew B DB (fun i j => DAu i j - θ i * B j - B i * θ j)
    (form3 B DAu - 2 * tri3 θ B B) (fun i j => by
      rw [hBdiff i j]; abel) ?_
  have hsplit : form3 B (fun i j => DAu i j - θ i * B j - B i * θ j) =
      form3 B DAu - form3 B (fun i j => θ i * B j) - form3 B (fun i j => B i * θ j) := by
    simp only [form3, mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib]
  rw [hsplit, form3_mul_eq_tri3, form3_mul_eq_tri3, cyc_tr3 B B θ, cyc_tr3 B θ B]
  ring

lemma tri3_add {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    wzw3 (fun i => θ i + B i) =
      wzw3 θ + 3 * tri3 θ θ B + 3 * tri3 θ B B + wzw3 B := by
  have hexp : ∀ σ : Equiv.Perm (Fin 3),
      (θ (σ 0) + B (σ 0)) * (θ (σ 1) + B (σ 1)) * (θ (σ 2) + B (σ 2)) =
      θ (σ 0) * θ (σ 1) * θ (σ 2) +
      (θ (σ 0) * θ (σ 1) * B (σ 2) + θ (σ 0) * B (σ 1) * θ (σ 2) + B (σ 0) * θ (σ 1) * θ (σ 2)) +
      (θ (σ 0) * B (σ 1) * B (σ 2) + B (σ 0) * θ (σ 1) * B (σ 2) + B (σ 0) * B (σ 1) * θ (σ 2)) +
      B (σ 0) * B (σ 1) * B (σ 2) := fun σ => by
    simp only [add_mul, mul_add]; abel
  unfold wzw3
  simp_rw [hexp, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  change tri3 θ θ θ + (tri3 θ θ B + tri3 θ B θ + tri3 B θ θ) +
    (tri3 θ B B + tri3 B θ B + tri3 B B θ) + tri3 B B B =
    tri3 θ θ θ + 3 * tri3 θ θ B + 3 * tri3 θ B B + tri3 B B B
  rw [cyc_tr3 θ B θ, cyc_tr3 B θ θ, cyc_tr3 B B θ, cyc_tr3 B θ B]
  ring

lemma dTrWedge_eval {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ DB : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (T_TA : ℂ)
    (hDθB : form3 B Dθ = -tri3 θ θ B)
    (hDBT : form3 θ DB = T_TA - 2 * tri3 θ θ B) :
    dTrWedge θ B Dθ DB = tri3 θ θ B - T_TA := by
  have ht1 : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (Dθ (σ 0) (σ 1) * B (σ 2)).trace) = form3 B Dθ := by
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 2 1
    have hc : Equiv.Perm.sign c = 1 := by decide
    refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hc, mul_one]
    rw [show c 0 = 2 by decide, show c 1 = 0 by decide, show c 2 = 1 by decide]
    congr 1; exact Matrix.trace_mul_comm _ _
  have ht2 : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (θ (σ 1) * DB (σ 0) (σ 2)).trace) = -form3 θ DB := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hsw : Equiv.Perm.sign sw = -1 := by decide
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hsw, mul_neg, mul_one,
      Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    rw [show sw 0 = 1 by decide, show sw 1 = 0 by decide, show sw 2 = 2 by decide]
  simp only [dTrWedge, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  rw [ht1, ht2, hDθB, hDBT]
  ring

lemma cs3_add {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ DB : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    cs3 (fun i => θ i + B i) (fun i j => Dθ i j + DB i j) =
      form3 θ Dθ + form3 θ DB + form3 B Dθ + form3 B DB +
        (2 / 3 : ℂ) * wzw3 (fun i => θ i + B i) := by
  have hmid : ∀ σ : Equiv.Perm (Fin 3),
      (θ (σ 0) + B (σ 0)) * (Dθ (σ 1) (σ 2) + DB (σ 1) (σ 2)) =
      θ (σ 0) * Dθ (σ 1) (σ 2) + θ (σ 0) * DB (σ 1) (σ 2) +
      B (σ 0) * Dθ (σ 1) (σ 2) + B (σ 0) * DB (σ 1) (σ 2) := fun σ => by
    simp only [add_mul, mul_add]; abel
  unfold cs3 wzw3 form3
  simp_rw [hmid]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [mul_left_comm _ (2 / 3 : ℂ)]

lemma conj_form3 {n : ℕ} (U Uinv : Matrix (Fin n) (Fin n) ℂ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (DA : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hR : U * Uinv = 1) :
    form3 (fun i => Uinv * A i * U) (fun i j => Uinv * DA i j * U) = form3 A DA := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  calc (Uinv * A (σ 0) * U * (Uinv * DA (σ 1) (σ 2) * U)).trace
      = (Uinv * (A (σ 0) * (U * Uinv) * DA (σ 1) (σ 2) * U)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Uinv * (A (σ 0) * DA (σ 1) (σ 2) * U)).trace := by rw [hR, Matrix.mul_one]
    _ = ((A (σ 0) * DA (σ 1) (σ 2) * U) * Uinv).trace := Matrix.trace_mul_comm _ _
    _ = (A (σ 0) * DA (σ 1) (σ 2)).trace := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

lemma conj_wzw3 {n : ℕ} (U Uinv : Matrix (Fin n) (Fin n) ℂ)
    (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hR : U * Uinv = 1) :
    wzw3 (fun i => Uinv * A i * U) = wzw3 A := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  calc (Uinv * A (σ 0) * U * (Uinv * A (σ 1) * U) * (Uinv * A (σ 2) * U)).trace
      = (Uinv * (A (σ 0) * (U * Uinv) * A (σ 1) * (U * Uinv) * A (σ 2) * U)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Uinv * (A (σ 0) * A (σ 1) * A (σ 2) * U)).trace := by
          rw [hR, Matrix.mul_one, Matrix.mul_one]
    _ = ((A (σ 0) * A (σ 1) * A (σ 2) * U) * Uinv).trace := Matrix.trace_mul_comm _ _
    _ = (A (σ 0) * A (σ 1) * A (σ 2)).trace := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

lemma cs3_eq_form3_wzw3 {n : ℕ} (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    cs3 A DA = form3 A DA + (2 / 3 : ℂ) * wzw3 A := by
  unfold cs3 form3 wzw3
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by ring

end OMA.P_mo_307260

open OMA.P_mo_307260 OMA.S_mo_307260 in
theorem OMA.solution : type_of% @OMA.S_mo_307260.main := by
  intro n U Uinv DU DDU A DA S k m hL hR hschwarz
  dsimp only
  let θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun i => Uinv * DU i
  let Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun i j => -(Uinv * DU i * Uinv * DU j) + Uinv * DDU i j
  let B : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun i => Uinv * A i * U
  let DAu : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun i j => Uinv * DA i j * U
  let DB : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun i j => -(Uinv * DU i * Uinv * A j * U) + Uinv * DA i j * U + Uinv * A j * DU i
  have h1 : ∀ X : Matrix (Fin n) (Fin n) ℂ, U * (Uinv * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have hmc : ∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i) := fun i j => by
    simp only [Dθ, θ, hschwarz j i, Matrix.mul_assoc]; abel
  have hBdiff : ∀ i j, DB i j - DB j i =
      (DAu i j - DAu j i) - θ i * B j + θ j * B i + B j * θ i - B i * θ j := fun i j => by
    simp only [DB, DAu, θ, B, Matrix.mul_assoc, h1]; abel
  have hcurv : ∀ i j, curv2 (fun r => θ r + B r) (fun r s => Dθ r s + DB r s) i j =
      Uinv * curv2 A DA i j * U := fun i j => by
    simp only [curv2, θ, Dθ, B, DB, add_mul, mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, h1, hschwarz j i]
    abel
  refine ⟨hmc, hcurv, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h i j; rw [hcurv i j, h i j, Matrix.mul_zero, Matrix.zero_mul]
    · intro h i j
      have h' := h i j
      rw [hcurv i j] at h'
      calc curv2 A DA i j
          = 1 * curv2 A DA i j * 1 := by simp
        _ = (U * Uinv) * curv2 A DA i j * (U * Uinv) := by rw [hR]
        _ = U * (Uinv * curv2 A DA i j * U) * Uinv := by simp only [Matrix.mul_assoc]
        _ = U * 0 * Uinv := by rw [h']
        _ = 0 := by simp
  · have hDθT := dtheta_T_eq θ Dθ hmc
    have hDθB := dtheta_B_eq θ B Dθ hmc
    have hDBT := dB_T_eq θ B DB DAu hBdiff
    have hDBB := dB_B_eq θ B DB DAu hBdiff
    have hcub := tri3_add θ B
    have hdTr := dTrWedge_eval θ B Dθ DB (form3 θ DAu) hDθB hDBT
    have hcsA' := cs3_add θ B Dθ DB
    have hcsA := cs3_eq_form3_wzw3 A DA
    have hAA := conj_form3 U Uinv A DA hR
    have hBBB := conj_wzw3 U Uinv A hR
    change form3 B DAu = form3 A DA at hAA
    change wzw3 B = wzw3 A at hBBB
    rw [hcsA', hDθT, hDBT, hDθB, hDBB, hcub, hAA, hBBB, hcsA, hdTr]
    ring
  · have harg : Complex.I * ((S + 2 * Real.pi * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) =
        Complex.I * (S : ℂ) + ((k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
