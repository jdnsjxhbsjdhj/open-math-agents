import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Structural automorphism identities for sigma on W1 = Frac(A_1(K(t_0, t_1))).

We prove OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2:
1. x1 != 0 and q != 0 in W1 (via the faithful differential operator representation on L[X]).
2. sigma (q * x1^-1) = q * x1^-1.
3. For all w in W1, sigma (sigma w) = (q * x1^-1)^-1 * w * (q * x1^-1).
-/

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

noncomputable section

private lemma map_ne_zero_of_inj {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hinj : Function.Injective h) {a : A} (ha : a ≠ 0) : h a ≠ 0 := by
  intro h0
  apply ha
  apply hinj
  rw [h0, map_zero]

private lemma charZero_fractionRing_mvPolynomial
    (K : Type) [Field K] [CharZero K] (s : ℕ) :
    CharZero (FractionRing (MvPolynomial (Fin s) K)) := by
  have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin s) K) :=
    MvPolynomial.C_injective (Fin s) K
  have hinj2 : Function.Injective
      (algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))) :=
    IsFractionRing.injective (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))).comp
        (MvPolynomial.C : K →+* MvPolynomial (Fin s) K)) :=
    hinj2.comp hinj1
  exact ⟨fun a b h => by
    apply Nat.cast_injective (R := K)
    apply hinj
    simpa only [map_natCast] using h⟩

private lemma weyl_frac_eq_on_gens {L W D : Type} {r : ℕ} [Field L] [DivisionRing W]
    [Algebra L W] [DivisionRing D]
    (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (f1 f2 : W →+* D)
    (hL : ∀ l : L, f1 (algebraMap L W l) = f2 (algebraMap L W l))
    (hx : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))))
    (hd : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))))) :
    ∀ w : W, f1 w = f2 w := by
  have hfree : ∀ p : Operators L r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) p)) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) p)) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 l =>
      have h1 : RingCon.mk' (ringConGen (WeylRel L r)) (algebraMap L (Operators L r) l) =
          algebraMap L (WeylAlgebra L r) l := rfl
      rw [h1, g.commutes]
      exact hL l
    | grade1 x =>
      cases x with
      | inl i => exact hx i
      | inr i => exact hd i
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul p q hp hq =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, hq]
  have halg : ∀ a : WeylAlgebra L r, f1 (g a) = f2 (g a) := by
    intro a
    rcases Quotient.exists_rep a with ⟨p, rfl⟩
    exact hfree p
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  change f1 (g a * (g b)⁻¹) = f2 (g a * (g b)⁻¹)
  rw [map_mul, map_inv₀, map_mul, map_inv₀, halg a, halg b]

section Weyl1Rep

variable (L : Type) [Field L]

private abbrev W (L : Type) [Field L] := WeylAlgebra L 1
private abbrev mkW (L : Type) [Field L] : Operators L 1 →+* W L :=
  RingCon.mk' (ringConGen (WeylRel L 1))
private def wx : W L := mkW L (FreeAlgebra.ι L (.inl 0))
private def wd : W L := mkW L (FreeAlgebra.ι L (.inr 0))

private lemma rel_d_x : wd L * wx L = wx L * wd L + 1 := by
  have h : mkW L (FreeAlgebra.ι L (.inr 0) * FreeAlgebra.ι L (.inl 0)) =
      mkW L (FreeAlgebra.ι L (.inl 0) * FreeAlgebra.ι L (.inr 0) + if (0 : Fin 1) = 0 then 1 else 0) :=
    Quotient.sound' (RingConGen.Rel.of _ _ (WeylRel.mixed (K := L) (r := 1) 0 0))
  simpa only [wd, wx, ↓reduceIte, map_mul, map_add, map_one] using h

private def diffRep : W L →ₐ[L] Module.End L (Polynomial L) :=
  RingCon.liftₐ (ringConGen (WeylRel L 1))
    (FreeAlgebra.lift L (Sum.elim
      (fun _ => LinearMap.mulLeft L Polynomial.X)
      (fun _ => Polynomial.derivative))) <| by
    grw [RingCon.ringConGen_le]
    intro a b h
    cases h with
    | positions i j => fin_cases i; fin_cases j; rfl
    | derivatives i j => fin_cases i; fin_cases j; rfl
    | mixed i j =>
      fin_cases i; fin_cases j
      apply LinearMap.ext
      intro f
      simp [Module.End.mul_apply, LinearMap.mulLeft_apply, add_comm]

private lemma diffRep_wx (p : Polynomial L) : diffRep L (wx L) p = Polynomial.X * p := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) =
      LinearMap.mulLeft L Polynomial.X := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ p) h

private lemma diffRep_wd (p : Polynomial L) : diffRep L (wd L) p = Polynomial.derivative p := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) =
      Polynomial.derivative := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ p) h

private lemma diffRep_alg (l : L) (p : Polynomial L) :
    diffRep L (algebraMap L (W L) l) p = l • p := by
  rw [AlgHom.commutes]
  rfl

private lemma diffRep_natCast (n : ℕ) (p : Polynomial L) :
    diffRep L (n : W L) p = (n : L) • p := by
  rw [← map_natCast (algebraMap L (W L)) n, diffRep_alg]

private lemma diffRep_mul (a b : W L) (p : Polynomial L) :
    diffRep L (a * b) p = diffRep L a (diffRep L b p) := by
  rw [map_mul, Module.End.mul_apply]

private lemma diffRep_add (a b : W L) (p : Polynomial L) :
    diffRep L (a + b) p = diffRep L a p + diffRep L b p := by
  rw [map_add, LinearMap.add_apply]

private lemma diffRep_sub (a b : W L) (p : Polynomial L) :
    diffRep L (a - b) p = diffRep L a p - diffRep L b p := by
  rw [map_sub, LinearMap.sub_apply]

private lemma diffRep_neg (a : W L) (p : Polynomial L) :
    diffRep L (-a) p = -(diffRep L a p) := by
  rw [map_neg, LinearMap.neg_apply]

private lemma diffRep_one (p : Polynomial L) : diffRep L 1 p = p := by
  rw [map_one]; rfl

private def HasTop {L : Type} [Field L] (p : Polynomial L) (d : ℕ) (a : L) : Prop :=
  p.coeff d = a ∧ ∀ m, d < m → p.coeff m = 0

private lemma hasTop_one : HasTop (1 : Polynomial L) 0 1 := by
  refine ⟨by simp, fun m hm => ?_⟩
  rw [Polynomial.coeff_one, if_neg (by omega)]

private lemma hasTop_weaken {p : Polynomial L} {d1 d2 : ℕ} {a : L}
    (h : HasTop p d1 a) (hlt : d1 < d2) : HasTop p d2 0 :=
  ⟨h.2 d2 hlt, fun m hm => h.2 m (lt_trans hlt hm)⟩

private lemma hasTop_add {p q : Polynomial L} {d : ℕ} {a b : L}
    (hp : HasTop p d a) (hq : HasTop q d b) : HasTop (p + q) d (a + b) :=
  ⟨by rw [Polynomial.coeff_add, hp.1, hq.1],
   fun m hm => by rw [Polynomial.coeff_add, hp.2 m hm, hq.2 m hm, add_zero]⟩

private lemma hasTop_sub {p q : Polynomial L} {d : ℕ} {a b : L}
    (hp : HasTop p d a) (hq : HasTop q d b) : HasTop (p - q) d (a - b) :=
  ⟨by rw [Polynomial.coeff_sub, hp.1, hq.1],
   fun m hm => by rw [Polynomial.coeff_sub, hp.2 m hm, hq.2 m hm, sub_zero]⟩

private lemma hasTop_smul {p : Polynomial L} {d : ℕ} {a : L} (c : L)
    (hp : HasTop p d a) : HasTop (c • p) d (c * a) :=
  ⟨by rw [Polynomial.coeff_smul, smul_eq_mul, hp.1],
   fun m hm => by rw [Polynomial.coeff_smul, smul_eq_mul, hp.2 m hm, mul_zero]⟩

private lemma hasTop_wx {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) : HasTop (diffRep L (wx L) p) (d + 1) a := by
  rw [diffRep_wx]
  refine ⟨by rw [Polynomial.coeff_X_mul, hp.1], fun m hm => ?_⟩
  cases m with
  | zero => omega
  | succ k =>
    rw [Polynomial.coeff_X_mul]
    exact hp.2 k (by omega)

private lemma hasTop_sA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    HasTop (diffRep L (-(2 * wd L * wx L)) p) d (-((2 : L) * (a * ((d + 1 : ℕ) : L)))) := by
  rw [diffRep_neg, diffRep_mul, diffRep_mul, diffRep_wx, diffRep_wd,
      show (2 : W L) = ((2 : ℕ) : W L) by norm_num, diffRep_natCast]
  refine ⟨?_, fun m hm => ?_⟩
  · simp only [Polynomial.coeff_neg, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hp.1, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
  · simp only [Polynomial.coeff_neg, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hp.2 m hm, zero_mul, mul_zero, neg_zero]

private lemma hasTop_omA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    HasTop (diffRep L (wx L + sA * sA - 1) p) (d + 1) a := by
  intro sA
  rw [diffRep_sub, diffRep_add, diffRep_mul, diffRep_one]
  have h1 : HasTop (diffRep L (wx L) p) (d + 1) a := hasTop_wx L hp
  have h2 : HasTop (diffRep L sA (diffRep L sA p)) (d + 1) 0 :=
    hasTop_weaken L (hasTop_sA L (hasTop_sA L hp)) (Nat.lt_succ_self d)
  have h3 : HasTop p (d + 1) 0 := hasTop_weaken L hp (Nat.lt_succ_self d)
  simpa only [add_zero, sub_zero] using hasTop_sub L (hasTop_add L h1 h2) h3

private lemma hasTop_om_sub_c (cL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let omA := wx L + sA * sA - 1
    let cA := algebraMap L (W L) cL
    HasTop (diffRep L (omA - cA) p) (d + 1) a := by
  intro sA omA cA
  rw [diffRep_sub, diffRep_alg]
  have h1 : HasTop (diffRep L omA p) (d + 1) a := hasTop_omA L hp
  have h2 : HasTop (cL • p) (d + 1) 0 :=
    hasTop_weaken L (hasTop_smul L cL hp) (Nat.lt_succ_self d)
  simpa only [sub_zero] using hasTop_sub L h1 h2

private lemma hasTop_qA (cL zL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    let qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
    HasTop (diffRep L qA p) (d + 2) a := by
  intro sA cA zA omA qA
  have h2cast : (2 : W L) = ((2 : ℕ) : W L) := by norm_num
  have h3cast : (3 : W L) = ((3 : ℕ) : W L) := by norm_num
  have h_z : HasTop (diffRep L zA p) (d + 2) 0 := by
    rw [diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L zL hp) (by omega)
  have h_om2 : HasTop (diffRep L (omA * omA) p) (d + 2) a := by
    rw [diffRep_mul]
    exact hasTop_omA L (hasTop_omA L hp)
  have h_2com : HasTop (diffRep L (2 * cA * omA) p) (d + 2) 0 := by
    rw [diffRep_mul, diffRep_mul, h2cast, diffRep_natCast, diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L (2 : L) (hasTop_smul L cL (hasTop_omA L hp))) (by omega)
  have h_om : HasTop (diffRep L omA p) (d + 2) 0 :=
    hasTop_weaken L (hasTop_omA L hp) (by omega)
  have h_3c : HasTop (diffRep L (3 * cA) p) (d + 2) 0 := by
    rw [diffRep_mul, h3cast, diffRep_natCast, diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L (3 : L) (hasTop_smul L cL hp)) (by omega)
  have h_2oms : HasTop (diffRep L (2 * (omA - cA) * sA) p) (d + 2) 0 := by
    rw [diffRep_mul, diffRep_mul, h2cast, diffRep_natCast]
    exact hasTop_weaken L
      (hasTop_smul L (2 : L) (hasTop_om_sub_c L cL (hasTop_sA L hp))) (by omega)
  dsimp only [qA]
  rw [diffRep_sub, diffRep_sub, diffRep_add, diffRep_sub, diffRep_add]
  have hcomb := hasTop_sub L (hasTop_sub L (hasTop_add L (hasTop_sub L
    (hasTop_add L h_z h_om2) h_2com) h_om) h_3c) h_2oms
  simpa only [zero_add, sub_zero, add_zero] using hcomb

private lemma wx_ne_zero : wx L ≠ 0 := by
  intro h0
  have h1 : HasTop (diffRep L (wx L) 1) 1 1 := hasTop_wx L (hasTop_one L)
  have hcoeff : (diffRep L (wx L) 1).coeff 1 = 1 := h1.1
  rw [h0, map_zero, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

private lemma qA_ne_zero (cL zL : L) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA ≠ 0 := by
  intro sA cA zA omA h0
  have h1 : HasTop (diffRep L
      (zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA) 1) 2 1 :=
    hasTop_qA L cL zL (hasTop_one L)
  have hcoeff := h1.1
  rw [h0, map_zero, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

end Weyl1Rep

private lemma sigma_square_identities
    {W1 : Type} [DivisionRing W1] [CharZero W1]
    (x1 d1 cW zW sW omW omP omM qW s1 x1' : W1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hc_comm : ∀ y : W1, cW * y = y * cW)
    (hz_comm : ∀ y : W1, zW * y = y * zW)
    (hsW_def : sW = -(2 * d1 * x1))
    (homW_def : omW = x1 + sW * sW - 1)
    (homP_def : omP = omW + 2 * sW + 1)
    (homM_def : omM = omW - 2 * sW + 1)
    (hqW_def : qW = zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW)
    (hs1_def : s1 = sW + 1 - 2 * x1 * qW⁻¹ * (omW - cW))
    (hx1'_def : x1' = omP - s1 * s1 + 1)
    (hx1 : x1 ≠ 0) (hqW : qW ≠ 0) (hx1' : x1' ≠ 0) :
    let q1 := zW + omP * omP - 2 * cW * omP + omP - 3 * cW - 2 * (omP - cW) * s1
    let g := qW * x1⁻¹
    let s2 := s1 + 1 - 2 * x1' * q1⁻¹ * (omP - cW)
    let om2 := omP + 2 * s1 + 1
    q1 = g * x1' ∧
    s2 = g⁻¹ * sW * g ∧
    om2 = g⁻¹ * omW * g := by
  intro q1 g s2 om2
  have h2_ne : (2 : W1) ≠ 0 := two_ne_zero
  have hg_ne : g ≠ 0 := mul_ne_zero hqW (inv_ne_zero hx1)
  have hsx1 : sW * x1 = x1 * sW - 2 * x1 := by
    rw [hsW_def]
    calc
      -(2 * d1 * x1) * x1 = -2 * (d1 * x1) * x1 := by noncomm_ring
      _ = -2 * (x1 * d1 + 1) * x1 := by rw [hd1x1]
      _ = x1 * -(2 * d1 * x1) - 2 * x1 := by noncomm_ring
  have hx1s : x1 * sW = sW * x1 + 2 * x1 := by
    rw [hsx1]; abel
  have hom_s : omW * sW - sW * omW = 2 * x1 := by
    calc
      omW * sW - sW * omW = (x1 + sW * sW - 1) * sW - sW * (x1 + sW * sW - 1) := by rw [homW_def]
      _ = x1 * sW - sW * x1 := by noncomm_ring
      _ = 2 * x1 := by rw [hx1s]; abel
  have hx1_om : x1 * omW = (omW + 4 * sW + 4) * x1 := by
    have hx1s2 : x1 * (sW * sW) = (sW * sW + 4 * sW + 4) * x1 := by
      calc
        x1 * (sW * sW) = (x1 * sW) * sW := by rw [← mul_assoc]
        _ = (sW * x1 + 2 * x1) * sW := by rw [hx1s]
        _ = sW * (x1 * sW) + 2 * (x1 * sW) := by noncomm_ring
        _ = sW * (sW * x1 + 2 * x1) + 2 * (sW * x1 + 2 * x1) := by rw [hx1s]
        _ = (sW * sW + 4 * sW + 4) * x1 := by noncomm_ring
    calc
      x1 * omW = x1 * (x1 + sW * sW - 1) := by rw [homW_def]
      _ = x1 * x1 + x1 * (sW * sW) - x1 := by noncomm_ring
      _ = x1 * x1 + (sW * sW + 4 * sW + 4) * x1 - x1 := by rw [hx1s2]
      _ = (x1 + sW * sW - 1 + 4 * sW + 4) * x1 := by noncomm_ring
      _ = (omW + 4 * sW + 4) * x1 := by rw [← homW_def]
  have hx1_om1 : x1 * (omW - 1) = (omW + 4 * sW + 3) * x1 := by
    calc
      x1 * (omW - 1) = x1 * omW - x1 := by noncomm_ring
      _ = (omW + 4 * sW + 4) * x1 - x1 := by rw [hx1_om]
      _ = (omW + 4 * sW + 3) * x1 := by noncomm_ring
  have homP_x1 : omP * x1 = x1 * omM := by
    have hs2x1 : sW * sW * x1 = x1 * (sW * sW - 4 * sW + 4) := by
      calc
        sW * sW * x1 = sW * (sW * x1) := by rw [mul_assoc]
        _ = sW * (x1 * sW - 2 * x1) := by rw [hsx1]
        _ = (sW * x1) * sW - 2 * (sW * x1) := by noncomm_ring
        _ = (x1 * sW - 2 * x1) * sW - 2 * (x1 * sW - 2 * x1) := by rw [hsx1]
        _ = x1 * (sW * sW - 4 * sW + 4) := by noncomm_ring
    calc
      omP * x1 = (x1 + sW * sW - 1 + 2 * sW + 1) * x1 := by rw [homP_def, homW_def]
      _ = x1 * x1 + sW * sW * x1 + 2 * (sW * x1) := by noncomm_ring
      _ = x1 * x1 + x1 * (sW * sW - 4 * sW + 4) + 2 * (x1 * sW - 2 * x1) := by rw [hs2x1, hsx1]
      _ = x1 * (x1 + sW * sW - 1 - 2 * sW + 1) := by noncomm_ring
      _ = x1 * omM := by rw [← homW_def, ← homM_def]
  have hq_om : qW * omW - omW * qW = 4 * (omW - cW) * x1 := by
    have hc_om : cW * omW = omW * cW := hc_comm omW
    have hz_om : zW * omW = omW * zW := hz_comm omW
    calc
      qW * omW - omW * qW
          = (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) * omW -
            omW * (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) := by
        rw [hqW_def]
      _ = (zW * omW - omW * zW) - 2 * (cW * omW - omW * cW) * omW -
            3 * (cW * omW - omW * cW) + 2 * omW * (omW * sW) - 2 * (omW * cW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by noncomm_ring
      _ = 2 * omW * (omW * sW) - 2 * (omW * cW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by
          rw [hz_om, hc_om, sub_self]; noncomm_ring
      _ = 2 * omW * (omW * sW) - 2 * (cW * omW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by rw [hc_om]
      _ = 2 * (omW - cW) * (omW * sW - sW * omW) := by noncomm_ring
      _ = 2 * (omW - cW) * (2 * x1) := by rw [hom_s]
      _ = 4 * (omW - cW) * x1 := by noncomm_ring
  have hq_om1 : qW * (omW - 1) - (omW - 1) * qW = 4 * (omW - cW) * x1 := by
    calc
      qW * (omW - 1) - (omW - 1) * qW = qW * omW - omW * qW := by noncomm_ring
      _ = 4 * (omW - cW) * x1 := hq_om
  have hq_s : qW * sW - sW * qW = (4 * omW - 4 * cW + 4 * sW + 2) * x1 := by
    have hc_s : cW * sW = sW * cW := hc_comm sW
    have hz_s : zW * sW = sW * zW := hz_comm sW
    have hom2_s : omW * omW * sW - sW * (omW * omW) = (4 * omW + 8 * sW + 8) * x1 := by
      calc
        omW * omW * sW - sW * (omW * omW)
            = omW * (omW * sW - sW * omW) + (omW * sW - sW * omW) * omW := by noncomm_ring
        _ = omW * (2 * x1) + (2 * x1) * omW := by rw [hom_s]
        _ = 2 * omW * x1 + 2 * (x1 * omW) := by noncomm_ring
        _ = 2 * omW * x1 + 2 * ((omW + 4 * sW + 4) * x1) := by rw [hx1_om]
        _ = (4 * omW + 8 * sW + 8) * x1 := by noncomm_ring
    have homs_s : -2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW) = -(4 * (sW + 2) * x1) := by
      calc
        -2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW)
            = -2 * (omW * sW - sW * omW) * sW + 2 * (cW * sW - sW * cW) * sW := by noncomm_ring
        _ = -2 * (2 * x1) * sW := by rw [hom_s, hc_s, sub_self]; noncomm_ring
        _ = -4 * (x1 * sW) := by noncomm_ring
        _ = -4 * (sW * x1 + 2 * x1) := by rw [hx1s]
        _ = -(4 * (sW + 2) * x1) := by noncomm_ring
    calc
      qW * sW - sW * qW
          = (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) * sW -
            sW * (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) := by
        rw [hqW_def]
      _ = (zW * sW - sW * zW) + (omW * omW * sW - sW * (omW * omW)) -
            2 * cW * (omW * sW - sW * omW) - 2 * (cW * sW - sW * cW) * omW +
            (omW * sW - sW * omW) - 3 * (cW * sW - sW * cW) +
            (-2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW)) := by noncomm_ring
      _ = (4 * omW + 8 * sW + 8) * x1 - 2 * cW * (2 * x1) + 2 * x1 + -(4 * (sW + 2) * x1) := by
        rw [hz_s, hc_s, sub_self, hom2_s, hom_s, homs_s]; noncomm_ring
      _ = (4 * omW - 4 * cW + 4 * sW + 2) * x1 := by noncomm_ring
  have hq_omM : qW * omM = omM * qW - 4 * (omP - cW) * x1 := by
    have hdiff : qW * omM - omM * qW = -(4 * (omP - cW) * x1) := by
      calc
        qW * omM - omM * qW = qW * (omW - 2 * sW + 1) - (omW - 2 * sW + 1) * qW := by rw [homM_def]
        _ = (qW * omW - omW * qW) - 2 * (qW * sW - sW * qW) := by noncomm_ring
        _ = 4 * (omW - cW) * x1 - 2 * ((4 * omW - 4 * cW + 4 * sW + 2) * x1) := by
          rw [hq_om, hq_s]
        _ = -(4 * (omW + 2 * sW + 1 - cW) * x1) := by noncomm_ring
        _ = -(4 * (omP - cW) * x1) := by rw [← homP_def]
    calc
      qW * omM = omM * qW + (qW * omM - omM * qW) := by abel
      _ = omM * qW + -(4 * (omP - cW) * x1) := by rw [hdiff]
      _ = omM * qW - 4 * (omP - cW) * x1 := by abel
  set R : W1 := 2 * x1 * qW⁻¹ * (omW - cW) with hR_def
  have hR_sq : 2 * R * R = (omW + 4 * sW + 3) * R - R * (omW - 1) := by
    have hqinv : (omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1) = 4 * qW⁻¹ * (omW - cW) * x1 * qW⁻¹ := by
      have h1 : qW⁻¹ * (qW * (omW - 1) - (omW - 1) * qW) * qW⁻¹ =
          (omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1) := by
        rw [mul_sub, sub_mul, ← mul_assoc qW⁻¹ qW (omW - 1), inv_mul_cancel₀ hqW, one_mul,
            mul_assoc qW⁻¹ ((omW - 1) * qW) qW⁻¹, mul_assoc (omW - 1) qW qW⁻¹,
            mul_inv_cancel₀ hqW, mul_one]
      rw [← h1, hq_om1]
      noncomm_ring
    have hom1_c : (omW - 1) * (omW - cW) = (omW - cW) * (omW - 1) := by
      have hc_om : cW * omW = omW * cW := hc_comm omW
      calc
        (omW - 1) * (omW - cW) = omW * omW - omW * cW - omW + cW := by noncomm_ring
        _ = omW * omW - cW * omW - omW + cW := by rw [hc_om]
        _ = (omW - cW) * (omW - 1) := by noncomm_ring
    calc
      2 * R * R
          = 2 * x1 * (4 * qW⁻¹ * (omW - cW) * x1 * qW⁻¹) * (omW - cW) := by
        rw [hR_def]; noncomm_ring
      _ = 2 * x1 * ((omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1)) * (omW - cW) := by rw [← hqinv]
      _ = 2 * (x1 * (omW - 1)) * qW⁻¹ * (omW - cW) -
          2 * x1 * qW⁻¹ * ((omW - 1) * (omW - cW)) := by noncomm_ring
      _ = 2 * ((omW + 4 * sW + 3) * x1) * qW⁻¹ * (omW - cW) -
          2 * x1 * qW⁻¹ * ((omW - cW) * (omW - 1)) := by rw [hx1_om1, hom1_c]
      _ = (omW + 4 * sW + 3) * R - R * (omW - 1) := by rw [hR_def]; noncomm_ring
  have homP_s : omP * sW - sW * omP = 2 * x1 := by
    calc
      omP * sW - sW * omP = (omW + 2 * sW + 1) * sW - sW * (omW + 2 * sW + 1) := by rw [homP_def]
      _ = omW * sW - sW * omW := by noncomm_ring
      _ = 2 * x1 := hom_s
  have h2x1'_eq : omP * s1 - s1 * omP = 2 * x1' := by
    have hs1_R : s1 = sW + 1 - R := hs1_def
    have hbase : omP - (sW + 1) * (sW + 1) + 1 = x1 := by
      rw [homP_def, homW_def]; noncomm_ring
    have hdiff : (omP * s1 - s1 * omP) - 2 * x1' = 0 := by
      calc
        (omP * s1 - s1 * omP) - 2 * x1'
            = (omP * sW - sW * omP) - omP * R + R * omP -
              2 * (omP - (sW + 1 - R) * (sW + 1 - R) + 1) := by
          rw [hx1'_def, hs1_R]; noncomm_ring
        _ = 2 * x1 - omP * R + R * omP - 2 * (omP - (sW + 1) * (sW + 1) + 1) -
            2 * (sW + 1) * R - 2 * R * (sW + 1) + 2 * R * R := by rw [homP_s]; noncomm_ring
        _ = -(omP + 2 * sW + 2) * R + R * (omP - 2 * sW - 2) + 2 * R * R := by
          rw [hbase]; noncomm_ring
        _ = -((omW + 4 * sW + 3) * R - R * (omW - 1)) + 2 * R * R := by
          rw [homP_def]; noncomm_ring
        _ = 0 := by rw [hR_sq]; abel
    exact sub_eq_zero.mp hdiff
  have hx1'_lin : x1' = x1 * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP) := by
    apply mul_left_cancel₀ h2_ne
    calc
      2 * x1' = omP * s1 - s1 * omP := h2x1'_eq.symm
      _ = (omP * sW - sW * omP) - 2 * (omP * x1) * qW⁻¹ * (omW - cW) +
          2 * x1 * qW⁻¹ * (omW - cW) * omP := by rw [hs1_def, hR_def]; noncomm_ring
      _ = 2 * x1 - 2 * (x1 * omM) * qW⁻¹ * (omW - cW) +
          2 * x1 * qW⁻¹ * (omW - cW) * omP := by rw [homP_s, homP_x1]
      _ = 2 * (x1 * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP)) := by noncomm_ring
  have hpoly1 : zW + omP * omP - 2 * cW * omP + omP - 3 * cW - 2 * (omP - cW) * (sW + 1) =
      qW - omM * (omW - cW) + (omW - cW) * omP := by
    have hc_om : cW * omW = omW * cW := hc_comm omW
    have hc_s : cW * sW = sW * cW := hc_comm sW
    have h_omP2 : omP * omP =
        omW * omW + 2 * omW * sW + 2 * sW * omW + 4 * sW * sW + 2 * omW + 4 * sW + 1 := by
      rw [homP_def]; noncomm_ring
    have h_t2 : 2 * (omP - cW) * (sW + 1) =
        2 * omW * sW + 2 * omW + 4 * sW * sW + 6 * sW + (1 + 1) - 2 * cW * sW - 2 * cW := by
      rw [homP_def]; noncomm_ring
    have h_t3 : 2 * cW * omP = 2 * cW * omW + 4 * cW * sW + 2 * cW := by
      rw [homP_def]; noncomm_ring
    have h_m1 : omM * (omW - cW) =
        omW * omW - omW * cW - 2 * sW * omW + 2 * (sW * cW) + omW - cW := by
      rw [homM_def]; noncomm_ring
    have h_m2 : (omW - cW) * omP =
        omW * omW + 2 * omW * sW + omW - cW * omW - 2 * cW * sW - cW := by
      rw [homP_def]; noncomm_ring
    have h_q : qW = zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * omW * sW + 2 * cW * sW := by
      rw [hqW_def]; noncomm_ring
    rw [h_omP2, h_t2, h_t3, h_m1, h_m2, h_q, homP_def, ← hc_om, ← hc_s]
    noncomm_ring
  have hq1_eq : q1 = g * x1' := by
    have h1 : g * x1' =
        qW - omM * (omW - cW) + (omW - cW) * omP + 4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
      calc
        g * x1' = qW * (x1⁻¹ * x1) * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP) := by
          dsimp only [g]; rw [hx1'_lin]; simp only [mul_assoc]
        _ = qW - (qW * omM) * qW⁻¹ * (omW - cW) + (qW * qW⁻¹) * (omW - cW) * omP := by
          rw [inv_mul_cancel₀ hx1, mul_one]; noncomm_ring
        _ = qW - (omM * qW - 4 * (omP - cW) * x1) * qW⁻¹ * (omW - cW) + (omW - cW) * omP := by
          rw [hq_omM, mul_inv_cancel₀ hqW, one_mul]
        _ = qW - omM * (qW * qW⁻¹) * (omW - cW) + 4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) +
            (omW - cW) * omP := by noncomm_ring
        _ = qW - omM * (omW - cW) + (omW - cW) * omP + 4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
          rw [mul_inv_cancel₀ hqW, mul_one]; abel
    have h4 : 2 * (omP - cW) * (2 * x1 * qW⁻¹ * (omW - cW)) =
        4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
      have h22 : (omP - cW) * (2 : W1) = (2 : W1) * (omP - cW) := by noncomm_ring
      calc
        2 * (omP - cW) * (2 * x1 * qW⁻¹ * (omW - cW))
            = 2 * ((omP - cW) * 2) * x1 * qW⁻¹ * (omW - cW) := by simp only [mul_assoc]
        _ = 2 * (2 * (omP - cW)) * x1 * qW⁻¹ * (omW - cW) := by rw [h22]
        _ = 4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
          have h224 : (2 : W1) * 2 = 4 := by norm_num
          rw [← mul_assoc (2 : W1) 2, h224]
    calc
      q1 = (zW + omP * omP - 2 * cW * omP + omP - 3 * cW - 2 * (omP - cW) * (sW + 1)) +
          4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
        dsimp only [q1]
        rw [hs1_def, hR_def, mul_sub, h4]
        abel
      _ = qW - omM * (omW - cW) + (omW - cW) * omP + 4 * (omP - cW) * x1 * qW⁻¹ * (omW - cW) := by
        rw [hpoly1]
      _ = g * x1' := h1.symm
  have hx1'_q1inv : x1' * q1⁻¹ = x1 * qW⁻¹ := by
    have hq1_inv : q1⁻¹ = x1'⁻¹ * (x1 * qW⁻¹) := by
      rw [hq1_eq]
      dsimp only [g]
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
    rw [hq1_inv, ← mul_assoc, mul_inv_cancel₀ hx1', one_mul]
  have hs2_eq : s2 = g⁻¹ * sW * g := by
    have hx1inv_s2 : x1⁻¹ * (sW + 2) = sW * x1⁻¹ := by
      have h1 : x1 * sW = (sW + 2) * x1 := by rw [hx1s]; noncomm_ring
      calc
        x1⁻¹ * (sW + 2) = x1⁻¹ * ((sW + 2) * x1) * x1⁻¹ := by
          rw [mul_assoc, mul_assoc (sW + 2), mul_inv_cancel₀ hx1, mul_one]
        _ = x1⁻¹ * (x1 * sW) * x1⁻¹ := by rw [← h1]
        _ = sW * x1⁻¹ := by rw [inv_mul_cancel_left₀ hx1]
    have hgs2 : g * s2 = sW * g := by
      have hqs2 : qW * sW - 2 * (omW + omP - 2 * cW) * x1 = sW * qW := by
        have h1 : 2 * (omW + omP - 2 * cW) * x1 = (4 * omW - 4 * cW + 4 * sW + 2) * x1 := by
          rw [homP_def]; noncomm_ring
        rw [h1, ← hq_s]
        abel
      calc
        g * s2 = g * (sW + 2 - 2 * x1 * qW⁻¹ * (omW + omP - 2 * cW)) := by
          dsimp only [s2]
          rw [mul_assoc (2 : W1) x1' q1⁻¹, hx1'_q1inv, hs1_def, hR_def]
          congr 1
          rw [show (2 : W1) = 1 + 1 by norm_num]
          noncomm_ring
        _ = qW * (x1⁻¹ * (sW + 2)) - 2 * (qW * (x1⁻¹ * x1) * qW⁻¹) * (omW + omP - 2 * cW) := by
          dsimp only [g]; noncomm_ring
        _ = qW * sW * x1⁻¹ - 2 * (omW + omP - 2 * cW) := by
          rw [hx1inv_s2, inv_mul_cancel₀ hx1, mul_one, mul_inv_cancel₀ hqW, mul_one]
          simp only [mul_assoc]
        _ = (qW * sW - 2 * (omW + omP - 2 * cW) * x1) * x1⁻¹ := by
          rw [sub_mul, mul_assoc (2 * (omW + omP - 2 * cW)) x1 x1⁻¹, mul_inv_cancel₀ hx1, mul_one]
        _ = sW * g := by rw [hqs2]; dsimp only [g]; simp only [mul_assoc]
    calc
      s2 = g⁻¹ * (g * s2) := (inv_mul_cancel_left₀ hg_ne s2).symm
      _ = g⁻¹ * sW * g := by rw [hgs2, mul_assoc]
  have hom2_eq : om2 = g⁻¹ * omW * g := by
    have hx1inv_om2 : x1⁻¹ * (omP + 2 * sW + 3) = omW * x1⁻¹ := by
      have h1 : x1 * omW = (omP + 2 * sW + 3) * x1 := by
        rw [hx1_om, homP_def]; noncomm_ring
      calc
        x1⁻¹ * (omP + 2 * sW + 3) = x1⁻¹ * ((omP + 2 * sW + 3) * x1) * x1⁻¹ := by
          rw [mul_assoc, mul_assoc (omP + 2 * sW + 3), mul_inv_cancel₀ hx1, mul_one]
        _ = x1⁻¹ * (x1 * omW) * x1⁻¹ := by rw [← h1]
        _ = omW * x1⁻¹ := by rw [inv_mul_cancel_left₀ hx1]
    have hgom2 : g * om2 = omW * g := by
      have hqom2 : qW * omW - 4 * (omW - cW) * x1 = omW * qW := by
        rw [← hq_om]; abel
      calc
        g * om2 = g * ((omP + 2 * sW + 3) - 4 * x1 * qW⁻¹ * (omW - cW)) := by
          dsimp only [om2]
          rw [hs1_def, hR_def]
          congr 1
          rw [show (3 : W1) = 1 + 1 + 1 by norm_num]
          noncomm_ring
        _ = qW * (x1⁻¹ * (omP + 2 * sW + 3)) - 4 * (qW * (x1⁻¹ * x1) * qW⁻¹) * (omW - cW) := by
          dsimp only [g]; noncomm_ring
        _ = qW * omW * x1⁻¹ - 4 * (omW - cW) := by
          rw [hx1inv_om2, inv_mul_cancel₀ hx1, mul_one, mul_inv_cancel₀ hqW, mul_one]
          simp only [mul_assoc]
        _ = (qW * omW - 4 * (omW - cW) * x1) * x1⁻¹ := by
          rw [sub_mul, mul_assoc (4 * (omW - cW)) x1 x1⁻¹, mul_inv_cancel₀ hx1, mul_one]
        _ = omW * g := by rw [hqom2]; dsimp only [g]; simp only [mul_assoc]
    calc
      om2 = g⁻¹ * (g * om2) := (inv_mul_cancel_left₀ hg_ne om2).symm
      _ = g⁻¹ * omW * g := by rw [hgom2, mul_assoc]
  exact ⟨hq1_eq, hs2_eq, hom2_eq⟩

theorem h2_proof : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro K _ _ _ L pL W1 _ _ g1 hg1 q1 x1 d1 s c z om q s1 σ hσL hσs hσx1
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  have _ : CharZero W1 := charZero_of_injective_algebraMap (algebraMap L W1).injective
  have h2_ne : (2 : W1) ≠ 0 := two_ne_zero
  set cL : L := pL (MvPolynomial.X 0)
  set zL : L := pL (MvPolynomial.X 1)
  set wxA := wx L
  set wdA := wd L
  set sA := -(2 * wdA * wxA)
  set cA := algebraMap L (W L) cL
  set zA := algebraMap L (W L) zL
  set omA := wxA + sA * sA - 1
  set qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
  have hg1_wx : g1 wxA = x1 := rfl
  have hg1_wd : g1 wdA = d1 := rfl
  have hg1_cA : g1 cA = c := g1.commutes cL
  have hg1_zA : g1 zA = z := g1.commutes zL
  have hg1_sA : g1 sA = s := by
    simp only [sA, s, map_neg, map_mul, map_ofNat, hg1_wd, hg1_wx]
  have hg1_omA : g1 omA = om := by
    simp only [omA, om, map_sub, map_add, map_mul, map_one, hg1_wx, hg1_sA]
  have hg1_qA : g1 qA = q := by
    simp only [qA, q, map_add, map_sub, map_mul, map_ofNat, hg1_zA, hg1_omA, hg1_cA, hg1_sA]
  have hx1_ne : x1 ≠ 0 := by
    rw [← hg1_wx]
    exact map_ne_zero_of_inj hg1.1 (wx_ne_zero L)
  have hq_ne : q ≠ 0 := by
    rw [← hg1_qA]
    exact map_ne_zero_of_inj hg1.1 (qA_ne_zero L cL zL)
  have hd1x1 : d1 * x1 = x1 * d1 + 1 := by
    change g1 (wd L) * g1 (wx L) = g1 (wx L) * g1 (wd L) + 1
    have h := congrArg g1 (rel_d_x L)
    simpa only [map_mul, map_add, map_one] using h
  have hc_comm : ∀ y : W1, c * y = y * c := fun y => Algebra.commutes cL y
  have hz_comm : ∀ y : W1, z * y = y * z := fun y => Algebra.commutes zL y
  set omP : W1 := om + 2 * s + 1
  set omM : W1 := om - 2 * s + 1
  set x1' : W1 := omP - s1 * s1 + 1
  have hx1'_ne : x1' ≠ 0 := by
    rw [← hσx1]
    exact map_ne_zero_of_inj σ.injective hx1_ne
  rcases sigma_square_identities x1 d1 c z s om omP omM q s1 x1'
      hd1x1 hc_comm hz_comm rfl rfl rfl rfl rfl rfl rfl hx1_ne hq_ne hx1'_ne
    with ⟨hq1_eq, hs2_eq, hom2_eq⟩
  have hσc : σ c = c := hσL cL
  have hσz : σ z = z := hσL zL
  have hσom : σ om = omP := by
    dsimp only [om]
    rw [map_sub, map_add, map_mul, map_one, hσx1, hσs]
    dsimp only [x1']
    abel
  have hσq : σ q = q * x1⁻¹ * x1' := by
    have h1 : σ q = z + omP * omP - 2 * c * omP + omP - 3 * c - 2 * (omP - c) * s1 := by
      dsimp only [q]
      simp only [map_add, map_sub, map_mul, map_ofNat, hσz, hσom, hσc, hσs]
    rw [h1, hq1_eq]
  set g : W1 := q * x1⁻¹
  have hg_ne : g ≠ 0 := mul_ne_zero hq_ne (inv_ne_zero hx1_ne)
  have hσg : σ g = g := by
    dsimp only [g]
    rw [map_mul, map_inv₀, hσq, hσx1]
    change q * x1⁻¹ * x1' * x1'⁻¹ = q * x1⁻¹
    rw [mul_assoc, mul_inv_cancel₀ hx1'_ne, mul_one]
  have hσ2s : σ (σ s) = g⁻¹ * s * g := by
    have h1 : σ (σ s) = s1 + 1 - 2 * x1' * (σ q)⁻¹ * (omP - c) := by
      rw [hσs]
      dsimp only [s1]
      simp only [map_sub, map_add, map_mul, map_inv₀, map_one, map_ofNat,
        hσs, hσx1, hσom, hσc]
      rfl
    have h2 : σ q = z + omP * omP - 2 * c * omP + omP - 3 * c - 2 * (omP - c) * s1 := by
      dsimp only [q]
      simp only [map_add, map_sub, map_mul, map_ofNat, hσz, hσom, hσc, hσs]
    rw [h1, h2]
    exact hs2_eq
  have hσ2om : σ (σ om) = g⁻¹ * om * g := by
    rw [hσom]
    dsimp only [omP]
    simp only [map_add, map_mul, map_one, map_ofNat, hσom, hσs]
    exact hom2_eq
  have hσ2x1 : σ (σ x1) = g⁻¹ * x1 * g := by
    have hx1_eq : x1 = om - s * s + 1 := by
      dsimp only [om]; abel
    calc
      σ (σ x1) = σ (σ (om - s * s + 1)) := by rw [← hx1_eq]
      _ = σ (σ om) - σ (σ s) * σ (σ s) + 1 := by
        simp only [map_add, map_sub, map_mul, map_one]
      _ = g⁻¹ * om * g - (g⁻¹ * s * g) * (g⁻¹ * s * g) + 1 := by rw [hσ2om, hσ2s]
      _ = g⁻¹ * om * g - g⁻¹ * (s * s) * g + g⁻¹ * 1 * g := by
        rw [mul_one, inv_mul_cancel₀ hg_ne]
        simp only [mul_assoc, mul_inv_cancel_left₀ hg_ne]
      _ = g⁻¹ * (om - s * s + 1) * g := by noncomm_ring
      _ = g⁻¹ * x1 * g := by rw [← hx1_eq]
  have hd1_eq : d1 = -((2 : W1)⁻¹ * s * x1⁻¹) := by
    have h1 : (2 : W1) * d1 * x1 = -s := by simp only [s, neg_neg]
    calc
      d1 = (2 : W1)⁻¹ * ((2 : W1) * d1 * x1) * x1⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one, inv_mul_cancel_left₀ h2_ne]
      _ = (2 : W1)⁻¹ * (-s) * x1⁻¹ := by rw [h1]
      _ = -((2 : W1)⁻¹ * s * x1⁻¹) := by rw [mul_neg, neg_mul]
  let conjG : W1 →+* W1 :=
    { toFun := fun w => g⁻¹ * w * g
      map_one' := by rw [mul_one, inv_mul_cancel₀ hg_ne]
      map_mul' := fun a b => by simp only [mul_assoc, mul_inv_cancel_left₀ hg_ne]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun a b => by rw [mul_add, add_mul] }
  have hσ2 : ∀ w : W1, σ (σ w) = g⁻¹ * w * g := by
    intro w
    change (σ.comp σ) w = conjG w
    apply weyl_frac_eq_on_gens g1 hg1 (σ.comp σ) conjG
    · intro l
      change σ (σ (algebraMap L W1 l)) = g⁻¹ * algebraMap L W1 l * g
      rw [hσL, hσL, mul_assoc, Algebra.commutes l g, ← mul_assoc, inv_mul_cancel₀ hg_ne, one_mul]
    · intro i
      fin_cases i
      exact hσ2x1
    · intro i
      fin_cases i
      change (σ.comp σ) d1 = conjG d1
      have hmap : ∀ (f : W1 →+* W1) (a b : W1),
          f (-((2 : W1)⁻¹ * a * b⁻¹)) = -((2 : W1)⁻¹ * f a * (f b)⁻¹) := fun f a b => by
        rw [map_neg, map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat]
      rw [hd1_eq, hmap (σ.comp σ) s x1, hmap conjG s x1]
      change -((2 : W1)⁻¹ * σ (σ s) * (σ (σ x1))⁻¹) =
        -((2 : W1)⁻¹ * (g⁻¹ * s * g) * (g⁻¹ * x1 * g)⁻¹)
      rw [hσ2s, hσ2x1]
  exact ⟨hx1_ne, hq_ne, hσg, hσ2⟩

end

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2.h2_proof
