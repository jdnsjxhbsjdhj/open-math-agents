import OMAStatements.S_mo_236981
import Mathlib

namespace OMA.P_mo_236981

open OMA.S_mo_236981

lemma sum_skew_sym {d : ℕ} {A : Type} [AddCommGroup A] [Module ℚ A]
    (g : Fin d → Fin d → ℚ) (h : Fin d → Fin d → A)
    (hg : ∀ b c, g b c = -g c b) (hh : ∀ b c, h b c = h c b) :
    ∑ b : Fin d, ∑ c : Fin d, g b c • h b c = 0 := by
  have hneg : (∑ b : Fin d, ∑ c : Fin d, g b c • h b c) =
      -(∑ b : Fin d, ∑ c : Fin d, g b c • h b c) :=
    calc ∑ b : Fin d, ∑ c : Fin d, g b c • h b c
        = ∑ c : Fin d, ∑ b : Fin d, g b c • h b c := Finset.sum_comm
      _ = ∑ c : Fin d, ∑ b : Fin d, -(g c b • h c b) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
            rw [hg b c, hh b c, neg_smul]
      _ = -(∑ c : Fin d, ∑ b : Fin d, g c b • h c b) := by
          simp only [Finset.sum_neg_distrib]
  set S : A := ∑ b : Fin d, ∑ c : Fin d, g b c • h b c
  have h2 : (2 : ℚ) • S = 0 := by
    calc (2 : ℚ) • S = S + S := by module
      _ = -S + S := congrArg (· + S) hneg
      _ = 0 := neg_add_cancel S
  calc S = (1 / 2 : ℚ) • ((2 : ℚ) • S) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

lemma jacobi_omega3 {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (ω : Fin d → A)
    (hf : IsLieStruct f) (hω : ∀ a b, ω a * ω b = -(ω b * ω a)) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      (f a b c * f b p q) • (ω p * ω q * ω c) = 0 := by
  let S : A := ∑ b : Fin d, ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
    (f a b c * f b p q) • (ω p * ω q * ω c)
  have hcyc : ∀ (x y z : Fin d), ω x * ω y * ω z = ω y * ω z * ω x := fun x y z => by
    calc ω x * ω y * ω z = -(ω y * ω x) * ω z := by rw [hω x y]
      _ = -(ω y * (ω x * ω z)) := by simp only [neg_mul, mul_assoc]
      _ = -(ω y * -(ω z * ω x)) := by rw [hω x z]
      _ = ω y * ω z * ω x := by simp only [mul_neg, neg_neg, mul_assoc]
  have sum3_rot : ∀ F : Fin d → Fin d → Fin d → A,
      (∑ x : Fin d, ∑ y : Fin d, ∑ z : Fin d, F x y z) =
      ∑ y : Fin d, ∑ z : Fin d, ∑ x : Fin d, F x y z := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hS1 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e c * f e p q) • (ω p * ω q * ω c) := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hS3 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e q * f e c p) • (ω p * ω q * ω c) := by
    rw [hS1, sum3_rot]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hcyc c p q]
  have hS2 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e p * f e q c) • (ω p * ω q * ω c) := by
    rw [hS3, sum3_rot]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hcyc c p q]
  have h3S : (3 : ℚ) • S = 0 := by
    calc (3 : ℚ) • S = S + S + S := by module
      _ = (∑ c, ∑ p, ∑ q, ∑ e, (f a e c * f e p q) • (ω p * ω q * ω c)) +
          (∑ c, ∑ p, ∑ q, ∑ e, (f a e p * f e q c) • (ω p * ω q * ω c)) +
          (∑ c, ∑ p, ∑ q, ∑ e, (f a e q * f e c p) • (ω p * ω q * ω c)) :=
            congrArg₂ (· + ·) (congrArg₂ (· + ·) hS1 hS2) hS3
      _ = ∑ c, ∑ p, ∑ q,
            (∑ e, (f a e c * f e p q + f a e p * f e q c + f a e q * f e c p)) •
              (ω p * ω q * ω c) := by
            simp only [← Finset.sum_add_distrib, Finset.sum_smul, add_smul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => ?_
            have hs : ∀ e, f a e c * f e p q + f a e p * f e q c + f a e q * f e c p =
                -(f a c e * f e p q + f a p e * f e q c + f a q e * f e c p) := fun e => by
              rw [hf.1 a e c, hf.1 a e p, hf.1 a e q]; ring
            simp only [hs, Finset.sum_neg_distrib, hf.2 a c p q, neg_zero, zero_smul]
  calc S = (1 / 3 : ℚ) • ((3 : ℚ) • S) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h3S, smul_zero]

lemma ce_omega_sq {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (ω : Fin d → A)
    (hf : IsLieStruct f) (hω : ∀ a b, ω a * ω b = -(ω b * ω a)) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * ω c - ω b * dOmegaCE f ω c) = 0 := by
  have h1 : ∀ b c, dOmegaCE f ω b * ω c =
      -(1 / 2 : ℚ) • ∑ p : Fin d, ∑ q : Fin d, f b p q • (ω p * ω q * ω c) := fun b c => by
    simp only [dOmegaCE, smul_mul_assoc, Finset.sum_mul]
  have h2 : ∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * dOmegaCE f ω c) =
      -(∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * ω c)) := by
    have hcomm : ∀ b c : Fin d, ω b * dOmegaCE f ω c = dOmegaCE f ω c * ω b := fun b c => by
      simp only [dOmegaCE, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine congrArg (fun x : A => -(1 / 2 : ℚ) • x) ?_
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      refine congrArg (fun x : A => f c p q • x) ?_
      calc ω b * (ω p * ω q) = -(ω p * ω b) * ω q := by rw [← mul_assoc, hω b p]
        _ = ω p * ω q * ω b := by simp only [neg_mul, mul_assoc, hω b q, mul_neg, neg_neg]
    calc ∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * dOmegaCE f ω c)
        = ∑ c : Fin d, ∑ b : Fin d, f a b c • (ω b * dOmegaCE f ω c) := Finset.sum_comm
      _ = ∑ c : Fin d, ∑ b : Fin d, -(f a c b • (dOmegaCE f ω c * ω b)) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
            rw [hf.1 a b c, hcomm b c, neg_smul]
      _ = -(∑ c : Fin d, ∑ b : Fin d, f a c b • (dOmegaCE f ω c * ω b)) := by
          simp only [Finset.sum_neg_distrib]
  simp only [smul_sub, Finset.sum_sub_distrib, h2, sub_neg_eq_add]
  have hzero : ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * ω c) = 0 := by
    simp_rw [h1, smul_smul, Finset.smul_sum, smul_smul]
    calc ∑ b, ∑ c, ∑ p, ∑ q, (f a b c * -(1 / 2) * f b p q) • (ω p * ω q * ω c)
        = -(1 / 2 : ℚ) • ∑ b, ∑ c, ∑ p, ∑ q, (f a b c * f b p q) • (ω p * ω q * ω c) := by
            simp only [Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            congr 1; ring
      _ = 0 := by rw [jacobi_omega3 f ω hf hω a, smul_zero]
  rw [hzero, add_zero]

lemma ce_phi_sq {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (φ ω : Fin d → A)
    (hf : IsLieStruct f) (hg : IsWeilGens φ ω) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * φ c - ω b * dPhi f φ ω c) = 0 := by
  have ht1 : ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * φ c) =
      -(1 / 2 : ℚ) • ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (∑ e : Fin d, f a e c * f e p q) • (ω p * ω q * φ c) := by
    calc ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * φ c)
        = ∑ b : Fin d, ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (-(1 / 2 : ℚ) * (f a b c * f b p q)) • (ω p * ω q * φ c) := by
            simp only [dOmegaCE, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            exact congrArg (fun r : ℚ => r • (ω p * ω q * φ c)) (by ring)
      _ = ∑ c : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (-(1 / 2 : ℚ) * (f a b c * f b p q)) • (ω p * ω q * φ c) := Finset.sum_comm
      _ = ∑ c : Fin d, ∑ p : Fin d, ∑ b : Fin d, ∑ q : Fin d,
            (-(1 / 2 : ℚ) * (f a b c * f b p q)) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d,
            (-(1 / 2 : ℚ) * (f a b c * f b p q)) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = -(1 / 2 : ℚ) • ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (∑ e : Fin d, f a e c * f e p q) • (ω p * ω q * φ c) := by
            simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  have hjac : ∀ c p q, (∑ e : Fin d, f a e c * f e p q) =
      (∑ e : Fin d, (f a p e * f e q c - f a q e * f e p c)) := fun c p q => by
    have h0 := hf.2 a c p q
    have hrew : ∀ e, f a c e * f e p q + f a p e * f e q c + f a q e * f e c p =
        -(f a e c * f e p q) + (f a p e * f e q c - f a q e * f e p c) := fun e => by
      rw [hf.1 a c e, hf.1 e c p]; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h0
    linarith
  have h2_eq : -(∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * dPhi f φ ω c)) =
      ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (∑ e : Fin d, f a p e * f e q c) • (ω p * ω q * φ c) := by
    calc -(∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * dPhi f φ ω c))
        = ∑ p : Fin d, ∑ e : Fin d, ∑ q : Fin d, ∑ c : Fin d,
            (f a p e * f e q c) • (ω p * ω q * φ c) := by
            simp only [dPhi, mul_neg, smul_neg, Finset.sum_neg_distrib, neg_neg,
              Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, mul_assoc]
      _ = ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d, ∑ c : Fin d,
            (f a p e * f e q c) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin d, ∑ q : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (f a p e * f e q c) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin d, ∑ c : Fin d, ∑ q : Fin d, ∑ e : Fin d,
            (f a p e * f e q c) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
            (f a p e * f e q c) • (ω p * ω q * φ c) := Finset.sum_comm
      _ = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (∑ e : Fin d, f a p e * f e q c) • (ω p * ω q * φ c) := by
            simp only [Finset.sum_smul]
  have hanti : ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      (∑ e : Fin d, f a q e * f e p c) • (ω p * ω q * φ c) =
      -(∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (∑ e : Fin d, f a p e * f e q c) • (ω p * ω q * φ c)) :=
    calc ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (∑ e : Fin d, f a q e * f e p c) • (ω p * ω q * φ c)
        = ∑ c : Fin d, ∑ q : Fin d, ∑ p : Fin d,
            (∑ e : Fin d, f a q e * f e p c) • (ω p * ω q * φ c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ q : Fin d, ∑ p : Fin d,
            -((∑ e : Fin d, f a q e * f e p c) • (ω q * ω p * φ c)) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun p _ => by rw [hg.2.2 p q, neg_mul, smul_neg]
      _ = -(∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (∑ e : Fin d, f a p e * f e q c) • (ω p * ω q * φ c)) := by
            simp only [Finset.sum_neg_distrib]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ht1, h2_eq]
  have h1' : -(1 / 2 : ℚ) • ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      (∑ e : Fin d, f a e c * f e p q) • (ω p * ω q * φ c) =
      -(1 / 2 : ℚ) • (∑ c, ∑ p, ∑ q, (∑ e, f a p e * f e q c) • (ω p * ω q * φ c) -
        ∑ c, ∑ p, ∑ q, (∑ e, f a q e * f e p c) • (ω p * ω q * φ c)) := by
    congr 1; simp_rw [hjac, Finset.sum_sub_distrib, sub_smul, Finset.sum_sub_distrib]
  rw [h1', hanti, sub_neg_eq_add]
  module

end OMA.P_mo_236981

open OMA.P_mo_236981 OMA.S_mo_236981 in
theorem OMA.solution : type_of% @OMA.S_mo_236981.main := by
  intro d f A _ _ φ ω M _ _ C η hf hg
  dsimp only
  have hφ_van : ∀ a, ∑ b : Fin d, ∑ c : Fin d, f a b c • (φ b * φ c) = 0 := fun a =>
    sum_skew_sym (f a) (fun b c => φ b * φ c) (hf.1 a) (hg.1)
  have hshift : ∀ a, -(1 / 2 : ℚ) • ∑ b : Fin d, ∑ c : Fin d,
      f a b c • (φ b * ω c - ω b * φ c) + dPhi f φ ω a = 0 := fun a => by
    have hswap : ∑ b : Fin d, ∑ c : Fin d, f a b c • (φ b * ω c) =
        -(∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * φ c)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg.2.1 b c, hf.1 a b c, neg_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, hswap, dPhi]
    module
  refine ⟨fun a => by simp [dOmega, dOmegaCE], ?_, ?_,
    fun a => by rw [ce_phi_sq f φ ω hf hg a, neg_zero],
    fun a => by rw [ce_omega_sq f ω hf hg.2.2 a, smul_zero], ?_⟩
  · intro a
    have : ∀ b c, dOmega f φ ω b * φ c - ω b * dPhi f φ ω c =
        (dOmegaCE f ω b * φ c - ω b * dPhi f φ ω c) + φ b * φ c := fun b c => by
      simp only [dOmega, dOmegaCE, add_mul]; abel
    simp_rw [this, smul_add, Finset.sum_add_distrib, ce_phi_sq f φ ω hf hg a, hφ_van a,
      add_zero, neg_zero]
  · intro a
    have : ∀ b c, dOmega f φ ω b * ω c - ω b * dOmega f φ ω c =
        (dOmegaCE f ω b * ω c - ω b * dOmegaCE f ω c) + (φ b * ω c - ω b * φ c) := fun b c => by
      simp only [dOmega, dOmegaCE, add_mul, mul_add]; abel
    simp_rw [this, smul_add, Finset.sum_add_distrib, ce_omega_sq f ω hf hg.2.2 a, zero_add]
    exact hshift a
  · intro hC
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a b => ?_⟩
    · have := congrFun (congrArg DFunLike.coe hC.1) η; exact this
    · intro a
      have h1 := congrFun (congrArg DFunLike.coe (hC.2.1 a)) (C.der η)
      have h2 := congrFun (congrArg DFunLike.coe (hC.2.1 a)) η
      have hd2 : C.der (C.der (C.contr a η)) = 0 := congrFun (congrArg DFunLike.coe hC.1) _
      have hd2' : C.der (C.der η) = 0 := congrFun (congrArg DFunLike.coe hC.1) η
      simp only [LinearMap.add_apply, LinearMap.comp_apply] at h1 h2
      rw [h1, h2, map_add, hd2, hd2', map_zero, zero_add, add_zero]
    · intro a
      have h := congrFun (congrArg DFunLike.coe (hC.2.1 a)) η
      simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
      rw [h]; abel
    · intro b c
      have h := congrFun (congrArg DFunLike.coe (hC.2.2.1 b c)) η
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] at h
      rw [h, sub_self]
    · intro b c
      have h := congrFun (congrArg DFunLike.coe (hC.2.2.2.1 b c)) η
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] at h
      rw [show C.contr c (C.lie b η) - C.lie b (C.contr c η) =
          -(C.lie b (C.contr c η) - C.contr c (C.lie b η)) by abel, h, neg_add_cancel]
    · have h := congrFun (congrArg DFunLike.coe (hC.2.2.2.2 a b)) η
      exact h
