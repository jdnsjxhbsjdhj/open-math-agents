import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H2

private lemma comm_inv {D : Type} [DivisionRing D] {a b : D} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a := by
  by_cases hb : b = 0
  · subst hb; simp
  · apply mul_left_cancel₀ hb
    apply mul_right_cancel₀ hb
    calc
      b * (a * b⁻¹) * b = (b * a) * (b⁻¹ * b) := by simp only [mul_assoc]
      _ = b * a := by rw [inv_mul_cancel₀ hb, mul_one]
      _ = a * b := h.symm
      _ = (b * b⁻¹) * a * b := by rw [mul_inv_cancel₀ hb, one_mul]
      _ = b * (b⁻¹ * a) * b := by simp only [mul_assoc]

private lemma comm_inv_left {D : Type} [DivisionRing D] {a b : D} (h : a * b = b * a) :
    a⁻¹ * b = b * a⁻¹ :=
  (comm_inv h.symm).symm

private lemma comm_add {D : Type} [Ring D] {a b c : D}
    (h1 : a * b = b * a) (h2 : a * c = c * a) : a * (b + c) = (b + c) * a := by
  rw [mul_add, add_mul, h1, h2]

private lemma comm_sub {D : Type} [Ring D] {a b c : D}
    (h1 : a * b = b * a) (h2 : a * c = c * a) : a * (b - c) = (b - c) * a := by
  rw [mul_sub, sub_mul, h1, h2]

private lemma comm_mul {D : Type} [Ring D] {a b c : D}
    (h1 : a * b = b * a) (h2 : a * c = c * a) : a * (b * c) = (b * c) * a := by
  rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]

private lemma comm_neg {D : Type} [Ring D] {a b : D}
    (h : a * b = b * a) : a * (-b) = (-b) * a := by
  rw [mul_neg, neg_mul, h]

private lemma comm_ofNat {D : Type} [Ring D] (n : ℕ) (a : D) :
    (n : D) * a = a * (n : D) := by
  exact (Nat.cast_commute n a).eq

private lemma centralizer_inv_mem {D : Type} [DivisionRing D] {S : Set D} {x : D}
    (hx : x ∈ Subring.centralizer S) : x⁻¹ ∈ Subring.centralizer S := by
  rw [Subring.mem_centralizer_iff] at hx ⊢
  intro s hs
  exact comm_inv (hx s hs)

private lemma center_isUnit_of_ne_zero {D : Type} [DivisionRing D] {S : Set D}
    {z : Subring.center (Subring.centralizer S)} (hz : z ≠ 0) : IsUnit z := by
  have hz_ne : ((z : Subring.centralizer S) : D) ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    apply Subtype.ext
    exact h0
  have hinv_memB : ((z : Subring.centralizer S) : D)⁻¹ ∈ Subring.centralizer S :=
    centralizer_inv_mem z.1.2
  let invB : Subring.centralizer S := ⟨((z : Subring.centralizer S) : D)⁻¹, hinv_memB⟩
  have hinv_memZ : invB ∈ Subring.center (Subring.centralizer S) := by
    rw [Subring.mem_center_iff]
    intro b
    apply Subtype.ext
    have hzb : ((z : Subring.centralizer S) : D) * (b : D) =
        (b : D) * ((z : Subring.centralizer S) : D) := by
      have h := (Subring.mem_center_iff.mp z.2 b).symm
      exact congrArg Subtype.val h
    exact (comm_inv_left hzb).symm
  let invZ : Subring.center (Subring.centralizer S) := ⟨invB, hinv_memZ⟩
  refine isUnit_iff_exists.mpr ⟨invZ, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hz_ne
  · apply Subtype.ext
    apply Subtype.ext
    exact inv_mul_cancel₀ hz_ne

private lemma mvPolynomial_eval₂_fin2
    {K R : Type} [CommSemiring K] [CommSemiring R]
    (f : K →+* R) (c0 c1 : R) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval₂Hom f (fun i : Fin 2 => if i = 0 then c0 else c1) p =
      ∑ d ∈ p.support, f (MvPolynomial.coeff d p) * c0 ^ (d 0) * c1 ^ (d 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, map_finsuppProd]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hprod : (d.prod fun i e =>
      MvPolynomial.eval₂Hom f (fun j : Fin 2 => if j = 0 then c0 else c1)
        (MvPolynomial.X i ^ e)) = c0 ^ (d 0) * c1 ^ (d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by rw [pow_zero, map_one]), Fin.prod_univ_two]
    simp only [map_pow, MvPolynomial.eval₂Hom_X', if_true, if_neg h10]
  rw [hprod, mul_assoc]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mk_weyl_hom
    (K : Type) [Field K]
    (DM : Type) [DivisionRing DM] [Algebra K DM]
    (C Z x0 d0 x1 d1 U : DM)
    (hU : U ≠ 0)
    (hCZ_comm : C * Z = Z * C)
    (hCx0 : C * x0 = x0 * C) (hCd0 : C * d0 = d0 * C)
    (hCx1 : C * x1 = x1 * C) (hCd1 : C * d1 = d1 * C)
    (hCU : C * U = U * C)
    (hZx0 : Z * x0 = x0 * Z) (hZd0 : Z * d0 = d0 * Z)
    (hZx1 : Z * x1 = x1 * Z) (hZd1 : Z * d1 = d1 * Z)
    (hZU : Z * U = U * Z)
    (hx0x1 : x0 * x1 = x1 * x0)
    (hd0d1 : d0 * d1 = d1 * d0)
    (hd0x0 : d0 * x0 = x0 * d0 + 1)
    (hd0x1 : d0 * x1 = x1 * d0)
    (hd1x0 : d1 * x0 = x0 * d1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hCZ : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
      ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) ≠ 0) :
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let qW := RingCon.mk' (ringConGen (WeylRel L 2))
    let aL := algebraMap L (WeylAlgebra L 2)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∃ (Φ : WeylAlgebra L 2 →+* DM),
      (∀ k : K, Φ (aL (pL (MvPolynomial.C k))) = algebraMap K DM k) ∧
      Φ (aL (pL (MvPolynomial.X 0))) = C ∧ Φ (aL (pL (MvPolynomial.X 1))) = Z ∧
      Φ (qW (FreeAlgebra.ι L (.inl 0))) = x0 ∧
      Φ (qW (FreeAlgebra.ι L (.inr 0))) = d0 ∧
      Φ (qW (FreeAlgebra.ι L (.inl 1))) = x1 ∧
      Φ (qW (FreeAlgebra.ι L (.inr 1))) = d1 ∧
      (∀ l : L, U⁻¹ * Φ (aL l) * U = Φ (aL l)) := by
  intro L qW aL pL
  let B : Subring DM := Subring.centralizer ({C, Z} : Set DM)
  let Z_B := Subring.center B
  have hmemB : ∀ x : DM, C * x = x * C → Z * x = x * Z → x ∈ B := by
    intro x hxC hxZ
    rw [Subring.mem_centralizer_iff]
    rintro y (rfl | rfl)
    · exact hxC
    · exact hxZ
  have hx0_B : x0 ∈ B := hmemB x0 hCx0 hZx0
  have hd0_B : d0 ∈ B := hmemB d0 hCd0 hZd0
  have hx1_B : x1 ∈ B := hmemB x1 hCx1 hZx1
  have hd1_B : d1 ∈ B := hmemB d1 hCd1 hZd1
  have hU_B : U ∈ B := hmemB U hCU hZU
  have hC_B : C ∈ B := hmemB C rfl hCZ_comm.symm
  have hZ_B : Z ∈ B := hmemB Z hCZ_comm rfl
  have hK_B : ∀ k : K, algebraMap K DM k ∈ B := fun k =>
    hmemB (algebraMap K DM k) (Algebra.commutes k C).symm (Algebra.commutes k Z).symm
  have hC_ZB : (⟨C, hC_B⟩ : B) ∈ Z_B := by
    rw [Subring.mem_center_iff]
    intro b
    apply Subtype.ext
    exact ((Subring.mem_centralizer_iff.mp b.2) C (Or.inl rfl)).symm
  have hZ_ZB : (⟨Z, hZ_B⟩ : B) ∈ Z_B := by
    rw [Subring.mem_center_iff]
    intro b
    apply Subtype.ext
    exact ((Subring.mem_centralizer_iff.mp b.2) Z (Or.inr rfl)).symm
  have hK_ZB : ∀ k : K, (⟨algebraMap K DM k, hK_B k⟩ : B) ∈ Z_B := by
    intro k
    rw [Subring.mem_center_iff]
    intro b
    apply Subtype.ext
    exact (Algebra.commutes k (b : DM)).symm
  let fK : K →+* Z_B :=
    { toFun := fun k => ⟨⟨algebraMap K DM k, hK_B k⟩, hK_ZB k⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one _
      map_mul' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact map_mul _ x y
      map_zero' := by apply Subtype.ext; apply Subtype.ext; exact map_zero _
      map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact map_add _ x y }
  let cZB : Z_B := ⟨⟨C, hC_B⟩, hC_ZB⟩
  let zZB : Z_B := ⟨⟨Z, hZ_B⟩, hZ_ZB⟩
  let φP : MvPolynomial (Fin 2) K →+* Z_B :=
    MvPolynomial.eval₂Hom fK (fun i : Fin 2 => if i = 0 then cZB else zZB)
  have hφP_val : ∀ p : MvPolynomial (Fin 2) K,
      ((φP p : B) : DM) =
        ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) := by
    intro p
    rw [mvPolynomial_eval₂_fin2]
    let emb : Z_B →+* DM := B.subtype.comp Z_B.subtype
    change emb (∑ d ∈ p.support, fK (MvPolynomial.coeff d p) * cZB ^ (d 0) * zZB ^ (d 1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_mul, map_pow, emb, RingHom.comp_apply, Subring.coe_subtype, fK, cZB, zZB,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hφP_units : ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) K), IsUnit (φP y) := by
    intro y
    apply center_isUnit_of_ne_zero
    intro h0
    have hval0 : ((φP y : B) : DM) = 0 := congrArg (fun t : Z_B => ((t : B) : DM)) h0
    rw [hφP_val] at hval0
    exact hCZ y.1 (nonZeroDivisors.ne_zero y.2) hval0
  let φL : L →+* Z_B := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K)) hφP_units
  let φLB : L →+* B := Z_B.subtype.comp φL
  have hφLB_comm : ∀ (l : L) (b : B), φLB l * b = b * φLB l := by
    intro l b
    exact (Subring.mem_center_iff.mp (φL l).2 b).symm
  let _ : Algebra L B := φLB.toAlgebra' hφLB_comm
  let x0B : B := ⟨x0, hx0_B⟩
  let d0B : B := ⟨d0, hd0_B⟩
  let x1B : B := ⟨x1, hx1_B⟩
  let d1B : B := ⟨d1, hd1_B⟩
  let genMap : Fin 2 ⊕ Fin 2 → B :=
    Sum.elim (fun i : Fin 2 => if i = 0 then x0B else x1B)
      (fun i : Fin 2 => if i = 0 then d0B else d1B)
  let ψ : Operators L 2 →ₐ[L] B := FreeAlgebra.lift L genMap
  let ψD : Operators L 2 →+* DM := B.subtype.comp ψ.toRingHom
  have hψD_x0 : ψD (FreeAlgebra.ι L (.inl 0)) = x0 := by
    change ((ψ (FreeAlgebra.ι L (.inl 0)) : B) : DM) = x0
    rw [FreeAlgebra.lift_ι_apply]; rfl
  have hψD_x1 : ψD (FreeAlgebra.ι L (.inl 1)) = x1 := by
    change ((ψ (FreeAlgebra.ι L (.inl 1)) : B) : DM) = x1
    rw [FreeAlgebra.lift_ι_apply]; rfl
  have hψD_d0 : ψD (FreeAlgebra.ι L (.inr 0)) = d0 := by
    change ((ψ (FreeAlgebra.ι L (.inr 0)) : B) : DM) = d0
    rw [FreeAlgebra.lift_ι_apply]; rfl
  have hψD_d1 : ψD (FreeAlgebra.ι L (.inr 1)) = d1 := by
    change ((ψ (FreeAlgebra.ι L (.inr 1)) : B) : DM) = d1
    rw [FreeAlgebra.lift_ι_apply]; rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcon : ringConGen (WeylRel L 2) ≤ RingCon.ker ψD := by
    rw [RingCon.ringConGen_le]
    intro a b hr
    change ψD a = ψD b
    cases hr with
    | positions i j =>
      rw [map_mul, map_mul]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rfl
      · rw [hψD_x0, hψD_x1]; exact hx0x1
      · rw [hψD_x0, hψD_x1]; exact hx0x1.symm
      · rfl
    | derivatives i j =>
      rw [map_mul, map_mul]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rfl
      · rw [hψD_d0, hψD_d1]; exact hd0d1
      · rw [hψD_d0, hψD_d1]; exact hd0d1.symm
      · rfl
    | mixed i j =>
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [if_pos rfl, map_mul, map_add, map_mul, map_one, hψD_d0, hψD_x0]; exact hd0x0
      · rw [if_neg h01, add_zero, map_mul, map_mul, hψD_d0, hψD_x1]; exact hd0x1
      · rw [if_neg h10, add_zero, map_mul, map_mul, hψD_d1, hψD_x0]; exact hd1x0
      · rw [if_pos rfl, map_mul, map_add, map_mul, map_one, hψD_d1, hψD_x1]; exact hd1x1
  let Φ : WeylAlgebra L 2 →+* DM := RingCon.lift (ringConGen (WeylRel L 2)) ψD hcon
  have hΦ_aL : ∀ l : L, Φ (aL l) = ((φL l : B) : DM) := by
    intro l
    have haL_eq : aL l = qW (algebraMap L (Operators L 2) l) := rfl
    rw [haL_eq]
    change ψD (algebraMap L (Operators L 2) l) = ((φL l : B) : DM)
    simp only [ψD, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ.commutes]
    rfl
  have hΦ_K : ∀ k : K, Φ (aL (pL (MvPolynomial.C k))) = algebraMap K DM k := by
    intro k
    rw [hΦ_aL]
    have h1 : φL (pL (MvPolynomial.C k)) = φP (MvPolynomial.C k) :=
      IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin 2) K)) hφP_units _
    rw [h1]
    simp only [φP, MvPolynomial.eval₂Hom_C, fK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hΦ_X0 : Φ (aL (pL (MvPolynomial.X 0))) = C := by
    rw [hΦ_aL]
    have h1 : φL (pL (MvPolynomial.X 0)) = φP (MvPolynomial.X 0) :=
      IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin 2) K)) hφP_units _
    rw [h1]
    simp only [φP, MvPolynomial.eval₂Hom_X', if_true, cZB]
  have hΦ_X1 : Φ (aL (pL (MvPolynomial.X 1))) = Z := by
    rw [hΦ_aL]
    have h1 : φL (pL (MvPolynomial.X 1)) = φP (MvPolynomial.X 1) :=
      IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin 2) K)) hφP_units _
    rw [h1]
    simp only [φP, MvPolynomial.eval₂Hom_X', if_neg h10, zZB]
  have hU_L : ∀ l : L, U⁻¹ * Φ (aL l) * U = Φ (aL l) := by
    intro l
    rw [hΦ_aL]
    have hcomm : ((φL l : B) : DM) * U = U * ((φL l : B) : DM) :=
      congrArg Subtype.val (hφLB_comm l ⟨U, hU_B⟩)
    rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
  exact ⟨Φ, hΦ_K, hΦ_X0, hΦ_X1, hψD_x0, hψD_d0, hψD_x1, hψD_d1, hU_L⟩

private lemma core_identities
    {DM : Type} [DivisionRing DM] (E F H U V C : DM)
    (hCE : C * E = E * C) (hCF : C * F = F * C) (hCH : C * H = H * C)
    (hHE : H * E = E * H + 2 * E) (hHF : H * F = F * H - 2 * F) (hEF : E * F = F * E + H)
    (hHU : H * U = U * H + U) (hHV : H * V = V * H - V)
    (hEU : E * U = U * E) (hEV : E * V = V * E + U)
    (hFU : F * U = U * F + V) (hFV : F * V = V * F)
    (hUV : U * V = V * U + 2 * (E * F + F * E) + H * H - C)
    (hU : U ≠ 0) :
    let Ω := 2 * (E * F + F * E) + H * H
    let S := 2 * E * V + U * H - U
    let s := U⁻¹ * S
    let A := Ω - s * s + 1
    let Z0 := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V
    let Z := Z0 - Ω * Ω + 2 * C * Ω + Ω + C
    let Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
    C * Ω = Ω * C ∧
    Ω * E = E * Ω ∧ Ω * F = F * Ω ∧ Ω * H = H * Ω ∧
    E * S = S * E ∧ E * s = s * E ∧
    U⁻¹ * H * U = H + 1 ∧ H * s = s * H ∧
    Ω * U = U * Ω + 2 * S + U ∧
    U * S = S * U + 2 * E * (Ω - C) - U * U ∧
    U * U * Ω - S * S + U * S + U * U = E * (Z0 + 2 * (Ω - C)) ∧
    U * U * A = E * Q ∧
    Ω * s - s * Ω = 2 * A := by
  intro Ω S s A Z0 Z Q
  have hUs_eq : U * s = S := by
    dsimp only [s]
    rw [mul_inv_cancel_left₀ hU]
  have hFE : F * E = E * F - H := eq_sub_of_add_eq hEF.symm
  have hUV_Om : U * V = V * U + Ω - C := by
    dsimp only [Ω]; rw [hUV]; abel
  have hOm_EF : Ω = 4 * E * F - 2 * H + H * H := by
    dsimp only [Ω]
    rw [hFE]
    noncomm_ring
  have hOm_FE : Ω = 4 * F * E + 2 * H + H * H := by
    dsimp only [Ω]
    rw [hEF]
    noncomm_ring
  have hCOm : C * Ω = Ω * C := by
    dsimp only [Ω]
    exact comm_add (comm_mul (comm_ofNat 2 C).symm (comm_add (comm_mul hCE hCF) (comm_mul hCF hCE)))
      (comm_mul hCH hCH)
  have hOmE : Ω * E = E * Ω := by
    have hH2E : H * H * E = E * (H * H) + 4 * E * H + 4 * E := by
      calc
        H * H * E = H * (H * E) := by rw [mul_assoc]
        _ = H * (E * H + 2 * E) := by rw [hHE]
        _ = (H * E) * H + 2 * (H * E) := by noncomm_ring
        _ = (E * H + 2 * E) * H + 2 * (E * H + 2 * E) := by rw [hHE]
        _ = E * (H * H) + 4 * E * H + 4 * E := by noncomm_ring
    have hEFE : 4 * E * F * E = 4 * E * (E * F - H) := by
      calc
        4 * E * F * E = 4 * E * (F * E) := by noncomm_ring
        _ = 4 * E * (E * F - H) := by rw [hFE]
    calc
      Ω * E = (4 * E * F - 2 * H + H * H) * E := by rw [hOm_EF]
      _ = 4 * E * F * E - 2 * (H * E) + H * H * E := by noncomm_ring
      _ = 4 * E * (E * F - H) - 2 * (E * H + 2 * E) + (E * (H * H) + 4 * E * H + 4 * E) := by
        rw [hEFE, hHE, hH2E]
      _ = E * (4 * E * F - 2 * H + H * H) := by noncomm_ring
      _ = E * Ω := by rw [← hOm_EF]
  have hOmF : Ω * F = F * Ω := by
    have hH2F : H * H * F = F * (H * H) - 4 * F * H + 4 * F := by
      calc
        H * H * F = H * (H * F) := by rw [mul_assoc]
        _ = H * (F * H - 2 * F) := by rw [hHF]
        _ = (H * F) * H - 2 * (H * F) := by noncomm_ring
        _ = (F * H - 2 * F) * H - 2 * (F * H - 2 * F) := by rw [hHF]
        _ = F * (H * H) - 4 * F * H + 4 * F := by noncomm_ring
    have hFEF : 4 * F * E * F = 4 * F * (F * E + H) := by
      calc
        4 * F * E * F = 4 * F * (E * F) := by noncomm_ring
        _ = 4 * F * (F * E + H) := by rw [hEF]
    calc
      Ω * F = (4 * F * E + 2 * H + H * H) * F := by rw [hOm_FE]
      _ = 4 * F * E * F + 2 * (H * F) + H * H * F := by noncomm_ring
      _ = 4 * F * (F * E + H) + 2 * (F * H - 2 * F) + (F * (H * H) - 4 * F * H + 4 * F) := by
        rw [hFEF, hHF, hH2F]
      _ = F * (4 * F * E + 2 * H + H * H) := by noncomm_ring
      _ = F * Ω := by rw [← hOm_FE]
  have hOmH : Ω * H = H * Ω := by
    have hHEF : H * (E * F) = (E * F) * H := by
      calc
        H * (E * F) = (H * E) * F := by rw [← mul_assoc]
        _ = (E * H + 2 * E) * F := by rw [hHE]
        _ = E * (H * F) + 2 * E * F := by noncomm_ring
        _ = E * (F * H - 2 * F) + 2 * E * F := by rw [hHF]
        _ = (E * F) * H := by noncomm_ring
    calc
      Ω * H = (4 * E * F - 2 * H + H * H) * H := by rw [hOm_EF]
      _ = 4 * ((E * F) * H) - 2 * H * H + H * H * H := by noncomm_ring
      _ = 4 * (H * (E * F)) - 2 * H * H + H * H * H := by rw [hHEF]
      _ = H * (4 * E * F - 2 * H + H * H) := by noncomm_ring
      _ = H * Ω := by rw [← hOm_EF]
  have hES : E * S = S * E := by
    have hEH : E * H = H * E - 2 * E := eq_sub_of_add_eq hHE.symm
    have hEUH : E * (U * H) = U * H * E - 2 * U * E := by
      calc
        E * (U * H) = (E * U) * H := by rw [← mul_assoc]
        _ = (U * E) * H := by rw [hEU]
        _ = U * (E * H) := by rw [mul_assoc]
        _ = U * (H * E - 2 * E) := by rw [hEH]
        _ = U * H * E - 2 * U * E := by noncomm_ring
    calc
      E * S = 2 * E * (E * V) + E * (U * H) - E * U := by dsimp only [S]; noncomm_ring
      _ = 2 * E * (V * E + U) + (U * H * E - 2 * U * E) - U * E := by rw [hEV, hEUH, hEU]
      _ = 2 * E * V * E + 2 * (E * U) + U * H * E - 2 * U * E - U * E := by noncomm_ring
      _ = 2 * E * V * E + 2 * (U * E) + U * H * E - 2 * U * E - U * E := by rw [hEU]
      _ = S * E := by dsimp only [S]; noncomm_ring
  have hEs : E * s = s * E := by
    dsimp only [s]
    have h1 : E * U⁻¹ = U⁻¹ * E := comm_inv hEU
    calc
      E * (U⁻¹ * S) = (E * U⁻¹) * S := by rw [← mul_assoc]
      _ = U⁻¹ * (E * S) := by rw [h1, mul_assoc]
      _ = U⁻¹ * (S * E) := by rw [hES]
      _ = U⁻¹ * S * E := by rw [← mul_assoc]
  have hHS : H * S = S * H + S := by
    have hHEV : H * (E * V) = E * V * H + E * V := by
      calc
        H * (E * V) = (H * E) * V := by rw [← mul_assoc]
        _ = (E * H + 2 * E) * V := by rw [hHE]
        _ = E * (H * V) + 2 * E * V := by noncomm_ring
        _ = E * (V * H - V) + 2 * E * V := by rw [hHV]
        _ = E * V * H + E * V := by noncomm_ring
    calc
      H * S = 2 * (H * (E * V)) + (H * U) * H - H * U := by dsimp only [S]; noncomm_ring
      _ = 2 * (E * V * H + E * V) + (U * H + U) * H - (U * H + U) := by rw [hHEV, hHU]
      _ = S * H + S := by dsimp only [S]; noncomm_ring
  have hUH_rel : U⁻¹ * H * U = H + 1 := by
    calc
      U⁻¹ * H * U = U⁻¹ * (H * U) := by rw [mul_assoc]
      _ = U⁻¹ * (U * H + U) := by rw [hHU]
      _ = U⁻¹ * U * H + U⁻¹ * U := by noncomm_ring
      _ = H + 1 := by rw [inv_mul_cancel₀ hU, one_mul]
  have hHs : H * s = s * H := by
    have hUHU : U * H = (H - 1) * U := by
      calc
        U * H = H * U - U := eq_sub_of_add_eq hHU.symm
        _ = (H - 1) * U := by noncomm_ring
    apply mul_left_cancel₀ hU
    calc
      U * (H * s) = (U * H) * s := by rw [← mul_assoc]
      _ = (H - 1) * (U * s) := by rw [hUHU, mul_assoc]
      _ = (H - 1) * S := by rw [hUs_eq]
      _ = H * S - S := by noncomm_ring
      _ = S * H := by rw [hHS]; abel
      _ = U * (s * H) := by rw [← hUs_eq, mul_assoc]
  have hOmU : Ω * U = U * Ω + 2 * S + U := by
    have hEFU : E * F * U = U * E * F + E * V := by
      calc
        E * F * U = E * (F * U) := by rw [mul_assoc]
        _ = E * (U * F + V) := by rw [hFU]
        _ = (E * U) * F + E * V := by noncomm_ring
        _ = U * E * F + E * V := by rw [hEU]
    have hH2U : H * H * U = U * H * H + 2 * U * H + U := by
      calc
        H * H * U = H * (H * U) := by rw [mul_assoc]
        _ = H * (U * H + U) := by rw [hHU]
        _ = (H * U) * H + H * U := by noncomm_ring
        _ = (U * H + U) * H + (U * H + U) := by rw [hHU]
        _ = U * H * H + 2 * U * H + U := by noncomm_ring
    calc
      Ω * U = (4 * E * F - 2 * H + H * H) * U := by rw [hOm_EF]
      _ = 4 * (E * F * U) - 2 * (H * U) + H * H * U := by noncomm_ring
      _ = 4 * (U * E * F + E * V) - 2 * (U * H + U) + (U * H * H + 2 * U * H + U) := by
        rw [hEFU, hHU, hH2U]
      _ = U * (4 * E * F - 2 * H + H * H) + 2 * (2 * E * V + U * H - U) + U := by noncomm_ring
      _ = U * Ω + 2 * S + U := by rw [← hOm_EF]
  have hOmV : Ω * V = V * Ω + 4 * F * U - 2 * H * V - 3 * V := by
    have hFEV : F * E * V = V * F * E + F * U := by
      calc
        F * E * V = F * (E * V) := by rw [mul_assoc]
        _ = F * (V * E + U) := by rw [hEV]
        _ = (F * V) * E + F * U := by noncomm_ring
        _ = V * F * E + F * U := by rw [hFV]
    have hH2V : H * H * V = V * H * H - 2 * V * H + V := by
      calc
        H * H * V = H * (H * V) := by rw [mul_assoc]
        _ = H * (V * H - V) := by rw [hHV]
        _ = (H * V) * H - H * V := by noncomm_ring
        _ = (V * H - V) * H - (V * H - V) := by rw [hHV]
        _ = V * H * H - 2 * V * H + V := by noncomm_ring
    calc
      Ω * V = (4 * F * E + 2 * H + H * H) * V := by rw [hOm_FE]
      _ = 4 * (F * E * V) + 2 * (H * V) + H * H * V := by noncomm_ring
      _ = 4 * (V * F * E + F * U) + 2 * (V * H - V) + (V * H * H - 2 * V * H + V) := by
        rw [hFEV, hHV, hH2V]
      _ = V * (4 * F * E + 2 * H + H * H) + 4 * F * U - 2 * (V * H - V) - 3 * V := by
        noncomm_ring
      _ = V * Ω + 4 * F * U - 2 * H * V - 3 * V := by rw [← hOm_FE, ← hHV]; noncomm_ring
  have hUS : U * S = S * U + 2 * E * (Ω - C) - U * U := by
    have hU2H : U * U * H = U * H * U - U * U := by
      have h1 : U * (H * U) = U * (U * H + U) := congrArg (U * ·) hHU
      have h2 : U * H * U = U * U * H + U * U := by
        simpa only [mul_add, mul_assoc] using h1
      exact eq_sub_of_add_eq h2.symm
    calc
      U * S = 2 * (U * E) * V + U * U * H - U * U := by dsimp only [S]; noncomm_ring
      _ = 2 * E * (U * V) + (U * H * U - U * U) - U * U := by rw [← hEU, hU2H]; noncomm_ring
      _ = 2 * E * (V * U + Ω - C) + (U * H * U - U * U) - U * U := by rw [hUV_Om]
      _ = (2 * E * V + U * H - U) * U + 2 * E * (Ω - C) - U * U := by noncomm_ring
      _ = S * U + 2 * E * (Ω - C) - U * U := rfl
  have hU2s2 : U * U * (s * s) = S * S - U * S + 2 * E * (Ω - C) * s := by
    have hUSUinv : U * S * U⁻¹ = S - U + 2 * E * (Ω - C) * U⁻¹ := by
      apply mul_right_cancel₀ hU
      calc
        U * S * U⁻¹ * U = U * S := by rw [mul_assoc, inv_mul_cancel₀ hU, mul_one]
        _ = S * U + 2 * E * (Ω - C) - U * U := hUS
        _ = (S - U) * U + 2 * E * (Ω - C) * (U⁻¹ * U) := by
          rw [inv_mul_cancel₀ hU, mul_one]; noncomm_ring
        _ = (S - U + 2 * E * (Ω - C) * U⁻¹) * U := by noncomm_ring
    calc
      U * U * (s * s) = (U * (U * s) * U⁻¹) * (U * s) := by
        simp only [mul_assoc, inv_mul_cancel_left₀ hU]
      _ = (U * S * U⁻¹) * S := by rw [hUs_eq]
      _ = (S - U + 2 * E * (Ω - C) * U⁻¹) * S := by rw [hUSUinv]
      _ = S * S - U * S + 2 * E * (Ω - C) * (U⁻¹ * S) := by noncomm_ring
      _ = S * S - U * S + 2 * E * (Ω - C) * s := rfl
  have hPolyA : U * U * Ω - S * S + U * S + U * U = E * (Z0 + 2 * (Ω - C)) := by
    let T1 : DM := U * (H - 1)
    have hS_T1 : S = 2 * E * V + T1 := by dsimp only [S, T1]; noncomm_ring
    have hT1_sq : T1 * T1 = U * U * (H * H - H) := by
      have hH1U : (H - 1) * U = U * H := by
        calc
          (H - 1) * U = H * U - U := by noncomm_ring
          _ = U * H := by rw [hHU]; abel
      calc
        T1 * T1 = U * ((H - 1) * U) * (H - 1) := by dsimp only [T1]; noncomm_ring
        _ = U * (U * H) * (H - 1) := by rw [hH1U]
        _ = U * U * (H * H - H) := by noncomm_ring
    have hpart1 : U * U * Ω + U * S + U * U - T1 * T1 = 4 * E * U * U * F + 2 * E * U * V := by
      have hUE2 : U * U * E = E * U * U := by
        calc
          U * U * E = U * (U * E) := by rw [mul_assoc]
          _ = U * (E * U) := by rw [hEU]
          _ = (U * E) * U := by rw [← mul_assoc]
          _ = E * U * U := by rw [← hEU]
      have hUS_exp : U * S = 2 * E * U * V + U * U * (H - 1) := by
        calc
          U * S = 2 * (U * E) * V + U * U * (H - 1) := by dsimp only [S]; noncomm_ring
          _ = 2 * E * U * V + U * U * (H - 1) := by rw [← hEU]; noncomm_ring
      calc
        U * U * Ω + U * S + U * U - T1 * T1
            = U * U * (4 * E * F - 2 * H + H * H) + (2 * E * U * V + U * U * (H - 1)) +
                U * U - U * U * (H * H - H) := by rw [hOm_EF, hUS_exp, hT1_sq]
        _ = 4 * (U * U * E) * F + 2 * E * U * V := by noncomm_ring
        _ = 4 * E * U * U * F + 2 * E * U * V := by rw [hUE2]; noncomm_ring
    have hH_VU : H * (V * U) = V * U * H := by
      calc
        H * (V * U) = (H * V) * U := by rw [← mul_assoc]
        _ = (V * H - V) * U := by rw [hHV]
        _ = V * (H * U) - V * U := by noncomm_ring
        _ = V * (U * H + U) - V * U := by rw [hHU]
        _ = V * U * H := by noncomm_ring
    have hT1_H2 : T1 = (H - 2) * U := by
      calc
        T1 = U * H - U := by dsimp only [T1]; noncomm_ring
        _ = (H * U - U) - U := by rw [hHU]; abel
        _ = (H - 2) * U := by noncomm_ring
    have hH2_E : (H - 2) * E = E * H := by
      calc
        (H - 2) * E = H * E - 2 * E := by noncomm_ring
        _ = E * H := by rw [hHE]; abel
    have h2T1EV : 2 * T1 * E * V = 2 * E * H * (U * V) := by
      calc
        2 * T1 * E * V = 2 * (H - 2) * (U * E) * V := by rw [hT1_H2]; noncomm_ring
        _ = 2 * ((H - 2) * E) * (U * V) := by rw [← hEU]; noncomm_ring
        _ = 2 * E * H * (U * V) := by rw [hH2_E]; noncomm_ring
    have h2EVT1 : 2 * E * V * T1 = 2 * E * H * (V * U) - 2 * E * (V * U) := by
      calc
        2 * E * V * T1 = 2 * E * (V * U * H) - 2 * E * (V * U) := by dsimp only [T1]; noncomm_ring
        _ = 2 * E * (H * (V * U)) - 2 * E * (V * U) := by rw [hH_VU]
        _ = 2 * E * H * (V * U) - 2 * E * (V * U) := by noncomm_ring
    have h4EVEV : 4 * E * V * (E * V) = 4 * E * E * V * V - 4 * E * (U * V) := by
      have hVE : V * E = E * V - U := eq_sub_of_add_eq hEV.symm
      calc
        4 * E * V * (E * V) = 4 * E * (V * E) * V := by noncomm_ring
        _ = 4 * E * (E * V - U) * V := by rw [hVE]
        _ = 4 * E * E * V * V - 4 * E * (U * V) := by noncomm_ring
    have hS2_sub : S * S - T1 * T1 =
        4 * E * E * V * V - 4 * E * (U * V) + 2 * E * H * (U * V + V * U) - 2 * E * (V * U) := by
      calc
        S * S - T1 * T1 = (2 * E * V + T1) * (2 * E * V + T1) - T1 * T1 := by rw [hS_T1]
        _ = 4 * E * V * (E * V) + 2 * E * V * T1 + 2 * T1 * E * V := by noncomm_ring
        _ = (4 * E * E * V * V - 4 * E * (U * V)) + (2 * E * H * (V * U) - 2 * E * (V * U)) +
            2 * E * H * (U * V) := by rw [h4EVEV, h2EVT1, h2T1EV]
        _ = 4 * E * E * V * V - 4 * E * (U * V) + 2 * E * H * (U * V + V * U) - 2 * E * (V * U) := by
          noncomm_ring
    have hFU2 : F * U * U = U * U * F + U * V + V * U := by
      calc
        F * U * U = (F * U) * U := rfl
        _ = (U * F + V) * U := by rw [hFU]
        _ = U * (F * U) + V * U := by noncomm_ring
        _ = U * (U * F + V) + V * U := by rw [hFU]
        _ = U * U * F + U * V + V * U := by noncomm_ring
    calc
      U * U * Ω - S * S + U * S + U * U
          = (U * U * Ω + U * S + U * U - T1 * T1) - (S * S - T1 * T1) := by abel
      _ = (4 * E * U * U * F + 2 * E * U * V) -
          (4 * E * E * V * V - 4 * E * (U * V) + 2 * E * H * (U * V + V * U) - 2 * E * (V * U)) := by
        rw [hpart1, hS2_sub]
      _ = E * (4 * (U * U * F + U * V + V * U) - 2 * H * (U * V + V * U) - 4 * E * V * V +
          2 * (U * V - V * U)) := by noncomm_ring
      _ = E * (4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V + 2 * (Ω - C)) := by
        rw [← hFU2, hUV_Om]; noncomm_ring
      _ = E * (Z0 + 2 * (Ω - C)) := rfl
  have hU2A : U * U * A = E * Q := by
    have hQ_eq : Q = Z0 + 2 * (Ω - C) - 2 * (Ω - C) * s := by
      dsimp only [Q, Z]; noncomm_ring
    calc
      U * U * A = U * U * (Ω - s * s + 1) := rfl
      _ = U * U * Ω - U * U * (s * s) + U * U := by noncomm_ring
      _ = U * U * Ω - (S * S - U * S + 2 * E * (Ω - C) * s) + U * U := by rw [hU2s2]
      _ = (U * U * Ω - S * S + U * S + U * U) - 2 * E * (Ω - C) * s := by abel
      _ = E * (Z0 + 2 * (Ω - C)) - 2 * E * (Ω - C) * s := by rw [hPolyA]
      _ = E * (Z0 + 2 * (Ω - C) - 2 * (Ω - C) * s) := by noncomm_ring
      _ = E * Q := by rw [← hQ_eq]
  have hOmS : Ω * S - S * Ω = 2 * U * Ω + S + 2 * U := by
    have hVH1 : V * (H - 1) = H * V := by
      calc
        V * (H - 1) = V * H - V := by noncomm_ring
        _ = H * V := hHV.symm
    have hEFU : E * F * U = U * E * F + E * V := by
      calc
        E * F * U = E * (F * U) := by rw [mul_assoc]
        _ = E * (U * F + V) := by rw [hFU]
        _ = (E * U) * F + E * V := by noncomm_ring
        _ = U * E * F + E * V := by rw [hEU]
    have h1 : Ω * (2 * E * V) - (2 * E * V) * Ω = 2 * E * (Ω * V - V * Ω) := by
      calc
        Ω * (2 * E * V) - (2 * E * V) * Ω = 2 * (Ω * E) * V - 2 * E * V * Ω := by noncomm_ring
        _ = 2 * (E * Ω) * V - 2 * E * V * Ω := by rw [hOmE]
        _ = 2 * E * (Ω * V - V * Ω) := by noncomm_ring
    have h2 : Ω * (U * (H - 1)) - (U * (H - 1)) * Ω = (Ω * U - U * Ω) * (H - 1) := by
      have hOmH1 : (H - 1) * Ω = Ω * (H - 1) := by
        calc
          (H - 1) * Ω = H * Ω - Ω := by noncomm_ring
          _ = Ω * H - Ω := by rw [hOmH]
          _ = Ω * (H - 1) := by noncomm_ring
      calc
        Ω * (U * (H - 1)) - (U * (H - 1)) * Ω = Ω * U * (H - 1) - U * ((H - 1) * Ω) := by
          noncomm_ring
        _ = Ω * U * (H - 1) - U * (Ω * (H - 1)) := by rw [hOmH1]
        _ = (Ω * U - U * Ω) * (H - 1) := by noncomm_ring
    have h3 : (2 * S + U) * (H - 1) =
        4 * E * H * V + 2 * U * H * H - 3 * U * H + U := by
      calc
        (2 * S + U) * (H - 1) = (4 * E * V + 2 * U * H - U) * (H - 1) := by
          dsimp only [S]; noncomm_ring
        _ = 4 * E * (V * (H - 1)) + (2 * U * H - U) * (H - 1) := by noncomm_ring
        _ = 4 * E * (H * V) + (2 * U * H - U) * (H - 1) := by rw [hVH1]
        _ = 4 * E * H * V + 2 * U * H * H - 3 * U * H + U := by noncomm_ring
    calc
      Ω * S - S * Ω
          = (Ω * (2 * E * V) - (2 * E * V) * Ω) + (Ω * (U * (H - 1)) - (U * (H - 1)) * Ω) := by
        dsimp only [S]; noncomm_ring
      _ = 2 * E * (Ω * V - V * Ω) + (Ω * U - U * Ω) * (H - 1) := by rw [h1, h2]
      _ = 2 * E * (4 * F * U - 2 * H * V - 3 * V) + (2 * S + U) * (H - 1) := by
        rw [hOmV, hOmU]; noncomm_ring
      _ = 8 * (E * F * U) - 4 * E * H * V - 6 * E * V +
          (4 * E * H * V + 2 * U * H * H - 3 * U * H + U) := by rw [h3]; noncomm_ring
      _ = 8 * (U * E * F + E * V) - 6 * E * V + 2 * U * H * H - 3 * U * H + U := by
        rw [hEFU]; abel
      _ = 2 * U * (4 * E * F - 2 * H + H * H) + (2 * E * V + U * H - U) + 2 * U := by
        noncomm_ring
      _ = 2 * U * Ω + S + 2 * U := by rw [← hOm_EF]
  have hOms : Ω * s - s * Ω = 2 * A := by
    have hU2OmUinv : U * U * Ω * U⁻¹ = U * Ω - 2 * S + U - 4 * E * (Ω - C) * U⁻¹ := by
      have hUOmUinv : U * Ω * U⁻¹ = Ω - 2 * S * U⁻¹ - 1 := by
        apply mul_right_cancel₀ hU
        calc
          U * Ω * U⁻¹ * U = U * Ω := by rw [mul_assoc, inv_mul_cancel₀ hU, mul_one]
          _ = Ω * U - 2 * S - U := by rw [hOmU]; abel
          _ = Ω * U - 2 * S * (U⁻¹ * U) - U := by rw [inv_mul_cancel₀ hU, mul_one]
          _ = (Ω - 2 * S * U⁻¹ - 1) * U := by noncomm_ring
      have hUSUinv : U * S * U⁻¹ = S - U + 2 * E * (Ω - C) * U⁻¹ := by
        apply mul_right_cancel₀ hU
        calc
          U * S * U⁻¹ * U = U * S := by rw [mul_assoc, inv_mul_cancel₀ hU, mul_one]
          _ = S * U + 2 * E * (Ω - C) - U * U := hUS
          _ = (S - U) * U + 2 * E * (Ω - C) * (U⁻¹ * U) := by
            rw [inv_mul_cancel₀ hU, mul_one]; noncomm_ring
          _ = (S - U + 2 * E * (Ω - C) * U⁻¹) * U := by noncomm_ring
      calc
        U * U * Ω * U⁻¹ = U * (U * Ω * U⁻¹) := by noncomm_ring
        _ = U * (Ω - 2 * S * U⁻¹ - 1) := by rw [hUOmUinv]
        _ = U * Ω - 2 * (U * S * U⁻¹) - U := by noncomm_ring
        _ = U * Ω - 2 * (S - U + 2 * E * (Ω - C) * U⁻¹) - U := by rw [hUSUinv]
        _ = U * Ω - 2 * S + U - 4 * E * (Ω - C) * U⁻¹ := by noncomm_ring
    apply mul_left_cancel₀ hU
    apply mul_left_cancel₀ hU
    have hLHS : U * (U * (Ω * s - s * Ω)) =
        (U * Ω - 2 * S + U) * S - U * S * Ω - 4 * E * (Ω - C) * s := by
      have h1 : U * (U * (Ω * s)) = (U * U * Ω * U⁻¹) * S := by
        calc
          U * (U * (Ω * s)) = (U * U * Ω * U⁻¹) * (U * s) := by
            simp only [mul_assoc, inv_mul_cancel_left₀ hU]
          _ = (U * U * Ω * U⁻¹) * S := by rw [hUs_eq]
      have h2 : U * (U * (s * Ω)) = U * S * Ω := by
        calc
          U * (U * (s * Ω)) = U * (U * s) * Ω := by simp only [mul_assoc]
          _ = U * S * Ω := by rw [hUs_eq]
      calc
        U * (U * (Ω * s - s * Ω)) = U * (U * (Ω * s)) - U * (U * (s * Ω)) := by noncomm_ring
        _ = (U * U * Ω * U⁻¹) * S - U * S * Ω := by rw [h1, h2]
        _ = (U * Ω - 2 * S + U - 4 * E * (Ω - C) * U⁻¹) * S - U * S * Ω := by rw [hU2OmUinv]
        _ = (U * Ω - 2 * S + U) * S - U * S * Ω - 4 * E * (Ω - C) * (U⁻¹ * S) := by noncomm_ring
        _ = (U * Ω - 2 * S + U) * S - U * S * Ω - 4 * E * (Ω - C) * s := rfl
    have hRHS : U * (U * (2 * A)) =
        2 * (U * U * Ω - S * S + U * S + U * U) - 4 * E * (Ω - C) * s := by
      calc
        U * (U * (2 * A)) = 2 * (U * U * A) := by noncomm_ring
        _ = 2 * (U * U * Ω - U * U * (s * s) + U * U) := by dsimp only [A]; noncomm_ring
        _ = 2 * (U * U * Ω - (S * S - U * S + 2 * E * (Ω - C) * s) + U * U) := by rw [hU2s2]
        _ = 2 * (U * U * Ω - S * S + U * S + U * U) - 4 * E * (Ω - C) * s := by noncomm_ring
    rw [hLHS, hRHS]
    have hpoly : (U * Ω - 2 * S + U) * S - U * S * Ω = 2 * (U * U * Ω - S * S + U * S + U * U) := by
      calc
        (U * Ω - 2 * S + U) * S - U * S * Ω = U * (Ω * S - S * Ω) - 2 * S * S + U * S := by
          noncomm_ring
        _ = U * (2 * U * Ω + S + 2 * U) - 2 * S * S + U * S := by rw [hOmS]
        _ = 2 * (U * U * Ω - S * S + U * S + U * U) := by noncomm_ring
    rw [hpoly]
  exact ⟨hCOm, hOmE, hOmF, hOmH, hES, hEs, hUH_rel, hHs, hOmU, hUS, hPolyA, hU2A, hOms⟩

private lemma Z_central
    {DM : Type} [DivisionRing DM] (E F H U V C Ω S Z0 Z : DM)
    (hCE : C * E = E * C) (hCF : C * F = F * C) (hCH : C * H = H * C)
    (hCU : C * U = U * C) (hCV : C * V = V * C)
    (hHE : H * E = E * H + 2 * E) (hHF : H * F = F * H - 2 * F) (hEF : E * F = F * E + H)
    (hEU : E * U = U * E) (hEV : E * V = V * E + U)
    (hFU : F * U = U * F + V) (hFV : F * V = V * F)
    (hE : E ≠ 0)
    (hCOm : C * Ω = Ω * C) (hOmE : Ω * E = E * Ω) (hOmF : Ω * F = F * Ω)
    (hES : E * S = S * E) (hOmU : Ω * U = U * Ω + 2 * S + U)
    (hUS : U * S = S * U + 2 * E * (Ω - C) - U * U)
    (hZ0_def : Z0 = 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V)
    (hZ_def : Z = Z0 - Ω * Ω + 2 * C * Ω + Ω + C)
    (hPolyA : U * U * Ω - S * S + U * S + U * U = E * (Z0 + 2 * (Ω - C))) :
    E * Z = Z * E ∧ F * Z = Z * F ∧ U * Z = Z * U ∧
    H * Z = Z * H ∧ V * Z = Z * V ∧ C * Z = Z * C := by
  have hFE : F * E = E * F - H := eq_sub_of_add_eq hEF.symm
  have hEZ0 : E * Z0 = Z0 * E := by
    have hE_UV : E * (U * V + V * U) = (U * V + V * U) * E + 2 * U * U := by
      calc
        E * (U * V + V * U) = (E * U) * V + (E * V) * U := by noncomm_ring
        _ = (U * E) * V + (V * E + U) * U := by rw [hEU, hEV]
        _ = U * (E * V) + (V * E + U) * U := by noncomm_ring
        _ = U * (V * E + U) + (V * E + U) * U := by rw [hEV]
        _ = U * V * E + V * (E * U) + 2 * U * U := by noncomm_ring
        _ = U * V * E + V * (U * E) + 2 * U * U := by rw [hEU]
        _ = (U * V + V * U) * E + 2 * U * U := by noncomm_ring
    have hEV2 : E * (V * V) = (V * V) * E + (U * V + V * U) := by
      calc
        E * (V * V) = (E * V) * V := by rw [← mul_assoc]
        _ = (V * E + U) * V := by rw [hEV]
        _ = V * (E * V) + U * V := by noncomm_ring
        _ = V * (V * E + U) + U * V := by rw [hEV]
        _ = (V * V) * E + (U * V + V * U) := by noncomm_ring
    have hE_FU2 : E * (F * U * U) = (F * U * U) * E + H * U * U := by
      calc
        E * (F * U * U) = (E * F) * U * U := by simp only [mul_assoc]
        _ = (F * E + H) * U * U := by rw [hEF]
        _ = F * (E * U) * U + H * U * U := by noncomm_ring
        _ = F * (U * E) * U + H * U * U := by rw [hEU]
        _ = F * U * (E * U) + H * U * U := by noncomm_ring
        _ = F * U * (U * E) + H * U * U := by rw [hEU]
        _ = (F * U * U) * E + H * U * U := by noncomm_ring
    have hE_HUV : E * (H * (U * V + V * U)) =
        (H * (U * V + V * U)) * E - 2 * E * (U * V + V * U) + 2 * H * U * U := by
      have hEH : E * H = H * E - 2 * E := eq_sub_of_add_eq hHE.symm
      calc
        E * (H * (U * V + V * U)) = (E * H) * (U * V + V * U) := by rw [← mul_assoc]
        _ = (H * E - 2 * E) * (U * V + V * U) := by rw [hEH]
        _ = H * (E * (U * V + V * U)) - 2 * E * (U * V + V * U) := by noncomm_ring
        _ = H * ((U * V + V * U) * E + 2 * U * U) - 2 * E * (U * V + V * U) := by rw [hE_UV]
        _ = (H * (U * V + V * U)) * E - 2 * E * (U * V + V * U) + 2 * H * U * U := by noncomm_ring
    calc
      E * Z0 = 4 * (E * (F * U * U)) - 2 * (E * (H * (U * V + V * U))) - 4 * E * (E * (V * V)) := by
        rw [hZ0_def]; noncomm_ring
      _ = 4 * ((F * U * U) * E + H * U * U) -
          2 * ((H * (U * V + V * U)) * E - 2 * E * (U * V + V * U) + 2 * H * U * U) -
          4 * E * ((V * V) * E + (U * V + V * U)) := by rw [hE_FU2, hE_HUV, hEV2]
      _ = (4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V) * E := by noncomm_ring
      _ = Z0 * E := by rw [← hZ0_def]
  have hEZ : E * Z = Z * E := by
    rw [hZ_def]
    exact comm_add (comm_add (comm_add (comm_sub hEZ0 (comm_mul hOmE.symm hOmE.symm))
      (comm_mul (comm_mul (comm_ofNat 2 E).symm hCE.symm) hOmE.symm)) hOmE.symm) hCE.symm
  have hFZ0 : F * Z0 = Z0 * F := by
    have hF_UV : F * (U * V + V * U) = (U * V + V * U) * F + 2 * V * V := by
      calc
        F * (U * V + V * U) = (F * U) * V + (F * V) * U := by noncomm_ring
        _ = (U * F + V) * V + (V * F) * U := by rw [hFU, hFV]
        _ = U * (F * V) + V * V + V * (F * U) := by noncomm_ring
        _ = U * (V * F) + V * V + V * (U * F + V) := by rw [hFV, hFU]
        _ = (U * V + V * U) * F + 2 * V * V := by noncomm_ring
    have hFU2 : F * (U * U) = (U * U) * F + (U * V + V * U) := by
      calc
        F * (U * U) = (F * U) * U := by rw [← mul_assoc]
        _ = (U * F + V) * U := by rw [hFU]
        _ = U * (F * U) + V * U := by noncomm_ring
        _ = U * (U * F + V) + V * U := by rw [hFU]
        _ = (U * U) * F + (U * V + V * U) := by noncomm_ring
    have hF_EV2 : F * (E * V * V) = (E * V * V) * F - H * V * V := by
      calc
        F * (E * V * V) = (F * E) * V * V := by simp only [mul_assoc]
        _ = (E * F - H) * V * V := by rw [hFE]
        _ = E * (F * V) * V - H * V * V := by noncomm_ring
        _ = E * (V * F) * V - H * V * V := by rw [hFV]
        _ = E * V * (F * V) - H * V * V := by noncomm_ring
        _ = E * V * (V * F) - H * V * V := by rw [hFV]
        _ = (E * V * V) * F - H * V * V := by noncomm_ring
    have hF_HUV : F * (H * (U * V + V * U)) =
        (H * (U * V + V * U)) * F + 2 * F * (U * V + V * U) + 2 * H * V * V := by
      have hFH : F * H = H * F + 2 * F := by rw [hHF]; abel
      calc
        F * (H * (U * V + V * U)) = (F * H) * (U * V + V * U) := by rw [← mul_assoc]
        _ = (H * F + 2 * F) * (U * V + V * U) := by rw [hFH]
        _ = H * (F * (U * V + V * U)) + 2 * F * (U * V + V * U) := by noncomm_ring
        _ = H * ((U * V + V * U) * F + 2 * V * V) + 2 * F * (U * V + V * U) := by rw [hF_UV]
        _ = (H * (U * V + V * U)) * F + 2 * F * (U * V + V * U) + 2 * H * V * V := by noncomm_ring
    calc
      F * Z0 = 4 * F * (F * (U * U)) - 2 * (F * (H * (U * V + V * U))) - 4 * (F * (E * V * V)) := by
        rw [hZ0_def]; noncomm_ring
      _ = 4 * F * ((U * U) * F + (U * V + V * U)) -
          2 * ((H * (U * V + V * U)) * F + 2 * F * (U * V + V * U) + 2 * H * V * V) -
          4 * ((E * V * V) * F - H * V * V) := by rw [hFU2, hF_HUV, hF_EV2]
      _ = (4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V) * F := by noncomm_ring
      _ = Z0 * F := by rw [← hZ0_def]
  have hFZ : F * Z = Z * F := by
    rw [hZ_def]
    exact comm_add (comm_add (comm_add (comm_sub hFZ0 (comm_mul hOmF.symm hOmF.symm))
      (comm_mul (comm_mul (comm_ofNat 2 F).symm hCF.symm) hOmF.symm)) hOmF.symm) hCF.symm
  have hUZ : U * Z = Z * U := by
    have hEZ_poly : E * Z = U * U * Ω - S * S + U * S + U * U - E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) := by
      have h1 : Z0 + 2 * (Ω - C) = Z + (Ω * Ω - 2 * C * Ω + Ω - 3 * C) := by
        rw [hZ_def]; noncomm_ring
      have h2 : E * Z + E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) =
          U * U * Ω - S * S + U * S + U * U := by
        calc
          E * Z + E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)
              = E * (Z + (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) := by rw [← mul_add]
          _ = E * (Z0 + 2 * (Ω - C)) := by rw [← h1]
          _ = U * U * Ω - S * S + U * S + U * U := hPolyA.symm
      exact eq_sub_of_add_eq h2
    have hU_Om_comm : U * Ω - Ω * U = -(2 * S + U) := by rw [hOmU]; abel
    have hU_S_comm : U * S - S * U = 2 * E * (Ω - C) - U * U := by rw [hUS]; abel
    have hU_S2 : U * (S * S) - (S * S) * U =
        2 * E * (Ω - C) * S + 2 * E * S * (Ω - C) - U * U * S - S * U * U := by
      have h1 : U * (S * S) - (S * S) * U = (U * S - S * U) * S + S * (U * S - S * U) := by
        noncomm_ring
      rw [h1, hU_S_comm]
      have hSE : S * E = E * S := hES.symm
      calc
        (2 * E * (Ω - C) - U * U) * S + S * (2 * E * (Ω - C) - U * U)
            = 2 * E * (Ω - C) * S - U * U * S + 2 * (S * E) * (Ω - C) - S * U * U := by
          noncomm_ring
        _ = 2 * E * (Ω - C) * S - U * U * S + 2 * (E * S) * (Ω - C) - S * U * U := by rw [hSE]
        _ = 2 * E * (Ω - C) * S + 2 * E * S * (Ω - C) - U * U * S - S * U * U := by noncomm_ring
    have hSU2 : S * U * U - U * U * S =
        -2 * E * U * (Ω - C) - 2 * E * (Ω - C) * U + 2 * U * U * U := by
      have h1 : S * U * U - U * U * S = -((U * S - S * U) * U + U * (U * S - S * U)) := by
        noncomm_ring
      rw [h1, hU_S_comm]
      have hUE : U * E = E * U := hEU.symm
      calc
        -((2 * E * (Ω - C) - U * U) * U + U * (2 * E * (Ω - C) - U * U))
            = -2 * E * (Ω - C) * U + U * U * U - 2 * (U * E) * (Ω - C) + U * U * U := by
          noncomm_ring
        _ = -2 * E * (Ω - C) * U + U * U * U - 2 * (E * U) * (Ω - C) + U * U * U := by rw [hUE]
        _ = -2 * E * U * (Ω - C) - 2 * E * (Ω - C) * U + 2 * U * U * U := by noncomm_ring
    have hU_Om2 : U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) - (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U =
        -((2 * S + U) * (Ω - C) + (Ω - C) * (2 * S + U) + (2 * S + U)) := by
      have hUC : U * C = C * U := hCU.symm
      have h1 : U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) - (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U =
          (U * Ω - Ω * U) * (Ω - C) + (Ω - C) * (U * Ω - Ω * U) + (U * Ω - Ω * U) := by
        have hC_UOm : C * (U * Ω) = U * (Ω * C) := by
          calc
            C * (U * Ω) = (C * U) * Ω := by rw [← mul_assoc]
            _ = (U * C) * Ω := by rw [hCU]
            _ = U * (C * Ω) := by rw [mul_assoc]
            _ = U * (Ω * C) := by rw [hCOm]
        have hC_OmU : C * (Ω * U) = Ω * (U * C) := by
          calc
            C * (Ω * U) = (C * Ω) * U := by rw [← mul_assoc]
            _ = (Ω * C) * U := by rw [hCOm]
            _ = Ω * (C * U) := by rw [mul_assoc]
            _ = Ω * (U * C) := by rw [hCU]
        calc
          U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) - (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U
              = U * Ω * Ω - 2 * (U * C) * Ω + U * Ω - 3 * (U * C) -
                (Ω * Ω * U - 2 * C * Ω * U + Ω * U - 3 * C * U) := by noncomm_ring
          _ = U * Ω * Ω - 2 * (C * (U * Ω)) + U * Ω - 3 * (C * U) -
              (Ω * Ω * U - 2 * (C * (Ω * U)) + Ω * U - 3 * C * U) := by rw [hUC]; noncomm_ring
          _ = U * Ω * Ω - Ω * Ω * U - C * (U * Ω) - U * (Ω * C) + C * (Ω * U) + Ω * (U * C) +
              (U * Ω - Ω * U) := by rw [hC_UOm, hC_OmU]; noncomm_ring
          _ = (U * Ω - Ω * U) * (Ω - C) + (Ω - C) * (U * Ω - Ω * U) + (U * Ω - Ω * U) := by
            noncomm_ring
      rw [h1, hU_Om_comm]
      noncomm_ring
    have hU_EZ : U * (E * Z) = (E * Z) * U := by
      apply sub_eq_zero.mp
      have hUE : U * E = E * U := hEU.symm
      have hcomm1 : U * (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) -
          (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) * U =
          E * (U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) - (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U) := by
        calc
          U * (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) - (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) * U
              = (U * E) * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) -
                E * ((Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U) := by noncomm_ring
          _ = E * (U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) - (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U) := by
            rw [hUE]; noncomm_ring
      calc
        U * (E * Z) - (E * Z) * U
            = U * U * (U * Ω - Ω * U) - (U * (S * S) - (S * S) * U) + U * (U * S - S * U) -
              (U * (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) -
                (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) * U) := by
          rw [hEZ_poly]; noncomm_ring
        _ = U * U * (-(2 * S + U)) -
            (2 * E * (Ω - C) * S + 2 * E * S * (Ω - C) - U * U * S - S * U * U) +
            U * (2 * E * (Ω - C) - U * U) -
            E * (-((2 * S + U) * (Ω - C) + (Ω - C) * (2 * S + U) + (2 * S + U))) := by
          rw [hU_Om_comm, hU_S2, hU_S_comm, hcomm1, hU_Om2]
        _ = (S * U * U - U * U * S) - 2 * U * U * U + 2 * (U * E) * (Ω - C) +
            E * (U * (Ω - C) + (Ω - C) * U + 2 * S + U) := by noncomm_ring
        _ = (-2 * E * U * (Ω - C) - 2 * E * (Ω - C) * U + 2 * U * U * U) - 2 * U * U * U +
            2 * (E * U) * (Ω - C) + E * (U * (Ω - C) + (Ω - C) * U + 2 * S + U) := by
          rw [hSU2, hUE]
        _ = E * (U * (Ω - C) - (Ω - C) * U + 2 * S + U) := by noncomm_ring
        _ = E * ((U * Ω - Ω * U) - (U * C - C * U) + 2 * S + U) := by noncomm_ring
        _ = E * (-(2 * S + U) - 0 + 2 * S + U) := by rw [hU_Om_comm, ← hCU, sub_self]
        _ = 0 := by noncomm_ring
    apply mul_left_cancel₀ hE
    calc
      E * (U * Z) = (E * U) * Z := by rw [← mul_assoc]
      _ = U * (E * Z) := by rw [hEU, mul_assoc]
      _ = (E * Z) * U := hU_EZ
      _ = E * (Z * U) := by rw [mul_assoc]
  have hHZ : H * Z = Z * H := by
    have hH_eq : H = E * F - F * E := by rw [hEF]; abel
    rw [hH_eq]
    exact (comm_sub (comm_mul hEZ.symm hFZ.symm) (comm_mul hFZ.symm hEZ.symm)).symm
  have hVZ : V * Z = Z * V := by
    have hV_eq : V = F * U - U * F := by rw [hFU]; abel
    rw [hV_eq]
    exact (comm_sub (comm_mul hFZ.symm hUZ.symm) (comm_mul hUZ.symm hFZ.symm)).symm
  have hCZ_comm : C * Z = Z * C := by
    rw [hZ_def]
    have hCZ0 : C * Z0 = Z0 * C := by
      rw [hZ0_def]
      exact comm_sub (comm_sub
        (comm_mul (comm_mul (comm_mul (comm_ofNat 4 C).symm hCF) hCU) hCU)
        (comm_mul (comm_mul (comm_ofNat 2 C).symm hCH)
          (comm_add (comm_mul hCU hCV) (comm_mul hCV hCU))))
        (comm_mul (comm_mul (comm_mul (comm_ofNat 4 C).symm hCE) hCV) hCV)
    exact comm_add (comm_add (comm_add (comm_sub hCZ0 (comm_mul hCOm hCOm))
      (comm_mul (comm_mul (comm_ofNat 2 C).symm rfl) hCOm)) hCOm) rfl
  exact ⟨hEZ, hFZ, hUZ, hHZ, hVZ, hCZ_comm⟩

theorem h2_proof : OMA.R_mo_365710_R1_H3_R1_H4_R1.H2 := by
  intro K _ _ _ DM _ _ E F H U V C
    hCE hCF hCH hCU hCV hHE hHF hEF hHU hHV hEU hEV hFU hFV hUV
    L Ω s A Z Q hE hU hA hQ hCZ qW aL pL
  have _ : CharZero DM := charZero_of_injective_algebraMap (algebraMap K DM).injective
  have h2_ne : (2 : DM) ≠ 0 := two_ne_zero
  let S : DM := 2 * E * V + U * H - U
  let Z0 : DM := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V
  rcases core_identities E F H U V C hCE hCF hCH hHE hHF hEF hHU hHV hEU hEV hFU hFV hUV hU with
    ⟨hCOm, hOmE, hOmF, hOmH, hES, hEs, hUH_rel, hHs, hOmU, hUS, hPolyA, hU2A, hOms⟩
  rcases Z_central E F H U V C Ω S Z0 Z hCE hCF hCH hCU hCV hHE hHF hEF hEU hEV hFU hFV hE
      hCOm hOmE hOmF hES hOmU hUS rfl rfl hPolyA with
    ⟨hEZ, hFZ, hUZ, hHZ, hVZ, hCZ_comm⟩
  have hUs_eq : U * s = S := by
    dsimp only [s, S]
    rw [mul_inv_cancel_left₀ hU]
  have h2inv_comm : ∀ x : DM, (2 : DM)⁻¹ * x = x * (2 : DM)⁻¹ := fun x =>
    comm_inv_left (comm_ofNat 2 x)
  have hCS : C * S = S * C := by
    dsimp only [S]
    exact comm_sub (comm_add (comm_mul (comm_mul (comm_ofNat 2 C).symm hCE) hCV)
      (comm_mul hCU hCH)) hCU
  have hCs : C * s = s * C := by
    dsimp only [s]
    exact comm_mul (comm_inv hCU) hCS
  have hCA : C * A = A * C := by
    dsimp only [A]
    exact comm_add (comm_sub hCOm (comm_mul hCs hCs)) (by simp)
  have hCd0 : C * ((2 : DM)⁻¹ * H * E⁻¹) = ((2 : DM)⁻¹ * H * E⁻¹) * C :=
    comm_mul (comm_mul (h2inv_comm C).symm hCH) (comm_inv hCE)
  have hCd1 : C * (-((2 : DM)⁻¹ * s * A⁻¹)) = (-((2 : DM)⁻¹ * s * A⁻¹)) * C :=
    comm_neg (comm_mul (comm_mul (h2inv_comm C).symm hCs) (comm_inv hCA))
  have hZOm : Z * Ω = Ω * Z := by
    dsimp only [Ω]
    exact comm_add (comm_mul (comm_ofNat 2 Z).symm
      (comm_add (comm_mul hEZ.symm hFZ.symm) (comm_mul hFZ.symm hEZ.symm)))
      (comm_mul hHZ.symm hHZ.symm)
  have hZS : Z * S = S * Z := by
    dsimp only [S]
    exact comm_sub (comm_add (comm_mul (comm_mul (comm_ofNat 2 Z).symm hEZ.symm) hVZ.symm)
      (comm_mul hUZ.symm hHZ.symm)) hUZ.symm
  have hZs : Z * s = s * Z := by
    dsimp only [s]
    exact comm_mul (comm_inv hUZ.symm) hZS
  have hZA : Z * A = A * Z := by
    dsimp only [A]
    exact comm_add (comm_sub hZOm (comm_mul hZs hZs)) (by simp)
  have hZd0 : Z * ((2 : DM)⁻¹ * H * E⁻¹) = ((2 : DM)⁻¹ * H * E⁻¹) * Z :=
    comm_mul (comm_mul (h2inv_comm Z).symm hHZ.symm) (comm_inv hEZ.symm)
  have hZd1 : Z * (-((2 : DM)⁻¹ * s * A⁻¹)) = (-((2 : DM)⁻¹ * s * A⁻¹)) * Z :=
    comm_neg (comm_mul (comm_mul (h2inv_comm Z).symm hZs) (comm_inv hZA))
  have hEA : E * A = A * E := by
    dsimp only [A]
    exact comm_add (comm_sub hOmE.symm (comm_mul hEs hEs)) (by simp)
  have hHA : H * A = A * H := by
    dsimp only [A]
    exact comm_add (comm_sub hOmH.symm (comm_mul hHs hHs)) (by simp)
  have hd0x0 : ((2 : DM)⁻¹ * H * E⁻¹) * E = E * ((2 : DM)⁻¹ * H * E⁻¹) + 1 := by
    have hEHEinv : E * H * E⁻¹ = H - 2 := by
      have hEH : E * H = H * E - 2 * E := eq_sub_of_add_eq hHE.symm
      calc
        E * H * E⁻¹ = (H * E - 2 * E) * E⁻¹ := by rw [hEH]
        _ = H * (E * E⁻¹) - 2 * (E * E⁻¹) := by noncomm_ring
        _ = H - 2 := by rw [mul_inv_cancel₀ hE, mul_one, mul_one]
    calc
      ((2 : DM)⁻¹ * H * E⁻¹) * E = (2 : DM)⁻¹ * H * (E⁻¹ * E) := by simp only [mul_assoc]
      _ = (2 : DM)⁻¹ * H := by rw [inv_mul_cancel₀ hE, mul_one]
      _ = (2 : DM)⁻¹ * (H - 2) + (2 : DM)⁻¹ * 2 := by noncomm_ring
      _ = (2 : DM)⁻¹ * (E * H * E⁻¹) + 1 := by rw [hEHEinv, inv_mul_cancel₀ h2_ne]
      _ = E * ((2 : DM)⁻¹ * H * E⁻¹) + 1 := by
        rw [← mul_assoc (2 : DM)⁻¹, ← mul_assoc (2 : DM)⁻¹, h2inv_comm E]; simp only [mul_assoc]
  have hd1x1 : (-((2 : DM)⁻¹ * s * A⁻¹)) * A = A * (-((2 : DM)⁻¹ * s * A⁻¹)) + 1 := by
    have hAs : A * s = s * A + 2 * A := by
      have h1 : A * s - s * A = Ω * s - s * Ω := by dsimp only [A]; noncomm_ring
      have h2 : A * s - s * A = 2 * A := h1.trans hOms
      rw [← h2]; abel
    have hAsAinv : A * s * A⁻¹ = s + 2 := by
      calc
        A * s * A⁻¹ = (s * A + 2 * A) * A⁻¹ := by rw [hAs]
        _ = s * (A * A⁻¹) + 2 * (A * A⁻¹) := by noncomm_ring
        _ = s + 2 := by rw [mul_inv_cancel₀ hA, mul_one, mul_one]
    calc
      (-((2 : DM)⁻¹ * s * A⁻¹)) * A = -((2 : DM)⁻¹ * s * (A⁻¹ * A)) := by
        rw [neg_mul]; simp only [mul_assoc]
      _ = -((2 : DM)⁻¹ * s) := by rw [inv_mul_cancel₀ hA, mul_one]
      _ = -((2 : DM)⁻¹ * (s + 2)) + (2 : DM)⁻¹ * 2 := by noncomm_ring
      _ = -((2 : DM)⁻¹ * (A * s * A⁻¹)) + 1 := by rw [hAsAinv, inv_mul_cancel₀ h2_ne]
      _ = A * (-((2 : DM)⁻¹ * s * A⁻¹)) + 1 := by
        rw [mul_neg, ← mul_assoc (2 : DM)⁻¹, ← mul_assoc (2 : DM)⁻¹, h2inv_comm A]
        simp only [mul_assoc]
  have hd0x1 : ((2 : DM)⁻¹ * H * E⁻¹) * A = A * ((2 : DM)⁻¹ * H * E⁻¹) :=
    (comm_mul (comm_mul (h2inv_comm A).symm hHA.symm) (comm_inv hEA.symm)).symm
  have hd1x0 : (-((2 : DM)⁻¹ * s * A⁻¹)) * E = E * (-((2 : DM)⁻¹ * s * A⁻¹)) :=
    (comm_neg (comm_mul (comm_mul (h2inv_comm E).symm hEs) (comm_inv hEA))).symm
  have hd0d1 : ((2 : DM)⁻¹ * H * E⁻¹) * (-((2 : DM)⁻¹ * s * A⁻¹)) =
      (-((2 : DM)⁻¹ * s * A⁻¹)) * ((2 : DM)⁻¹ * H * E⁻¹) := by
    have hcomm_d0_s : ((2 : DM)⁻¹ * H * E⁻¹) * s = s * ((2 : DM)⁻¹ * H * E⁻¹) :=
      (comm_mul (comm_mul (h2inv_comm s).symm hHs.symm) (comm_inv hEs.symm)).symm
    exact comm_neg (comm_mul (comm_mul (h2inv_comm _).symm hcomm_d0_s) (comm_inv hd0x1))
  rcases mk_weyl_hom K DM C Z E ((2 : DM)⁻¹ * H * E⁻¹) A (-((2 : DM)⁻¹ * s * A⁻¹)) U
      hU hCZ_comm hCE hCd0 hCA hCd1 hCU hEZ.symm hZd0 hZA hZd1 hUZ.symm
      hEA hd0d1 hd0x0 hd0x1 hd1x0 hd1x1 hCZ with
    ⟨Φ, hΦ_K, hΦ_X0, hΦ_X1, hΦ_x0, hΦ_d0, hΦ_x1, hΦ_d1, hU_L⟩
  have hUE : U⁻¹ * E * U = E := by
    rw [mul_assoc, hEU, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
  have hUs_conj : U⁻¹ * s * U = s + 1 - 2 * A * Q⁻¹ * (Ω - C) := by
    have hSU : S * U = U * S + U * U - 2 * E * (Ω - C) := by
      rw [hUS]; abel
    have hUsU : U * (U * (U⁻¹ * s * U)) = U * (U * s) + U * U - 2 * E * (Ω - C) := by
      calc
        U * (U * (U⁻¹ * s * U)) = U * (s * U) := by
          rw [mul_assoc U⁻¹ s U, mul_inv_cancel_left₀ hU]
        _ = (U * s) * U := by rw [← mul_assoc]
        _ = S * U := by rw [hUs_eq]
        _ = U * S + U * U - 2 * E * (Ω - C) := hSU
        _ = U * (U * s) + U * U - 2 * E * (Ω - C) := by rw [hUs_eq]
    have h2term : U * (U * (2 * A * Q⁻¹ * (Ω - C))) = 2 * E * (Ω - C) := by
      calc
        U * (U * (2 * A * Q⁻¹ * (Ω - C))) = 2 * (U * U * A) * Q⁻¹ * (Ω - C) := by noncomm_ring
        _ = 2 * (E * Q) * Q⁻¹ * (Ω - C) := by rw [hU2A]
        _ = 2 * E * (Q * Q⁻¹) * (Ω - C) := by noncomm_ring
        _ = 2 * E * (Ω - C) := by rw [mul_inv_cancel₀ hQ, mul_one]
    apply mul_left_cancel₀ hU
    apply mul_left_cancel₀ hU
    calc
      U * (U * (U⁻¹ * s * U)) = U * (U * s) + U * U - 2 * E * (Ω - C) := hUsU
      _ = U * (U * s) + U * U - U * (U * (2 * A * Q⁻¹ * (Ω - C))) := by rw [h2term]
      _ = U * (U * (s + 1 - 2 * A * Q⁻¹ * (Ω - C))) := by noncomm_ring
  have hUA_conj : U⁻¹ * A * U = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1 := by
    have hUOmU : U⁻¹ * Ω * U = Ω + 2 * s + 1 := by
      apply mul_left_cancel₀ hU
      calc
        U * (U⁻¹ * Ω * U) = Ω * U := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hU, one_mul]
        _ = U * Ω + 2 * S + U := hOmU
        _ = U * Ω + 2 * (U * s) + U := by rw [hUs_eq]
        _ = U * (Ω + 2 * s + 1) := by noncomm_ring
    have hUs2U : U⁻¹ * (s * s) * U = (U⁻¹ * s * U) * (U⁻¹ * s * U) := by
      simp only [mul_assoc, mul_inv_cancel_left₀ hU]
    calc
      U⁻¹ * A * U = U⁻¹ * (Ω - s * s + 1) * U := rfl
      _ = U⁻¹ * Ω * U - U⁻¹ * (s * s) * U + U⁻¹ * U := by noncomm_ring
      _ = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1 := by
        rw [hUOmU, hUs2U, inv_mul_cancel₀ hU]
  exact ⟨Φ, hΦ_K, hΦ_X0, hΦ_X1, hΦ_x0, hΦ_d0, hΦ_x1, hΦ_d1, hU_L, hU2A, hUE, hUH_rel,
    hUs_conj, hUA_conj⟩

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mo_365710_R1_H3_R1_H4_R1_H2.h2_proof
