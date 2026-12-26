import OMAStatements.S_mo_215080
import Mathlib

namespace MO215080Proof

open OMA.S_mo_215080 Complex Filter Topology

private lemma shiftMemPreimage (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (m n : Fin 2 → ℤ) (z : preimageSet Ω U) :
    z.1 + periodVec Ω m n ∈ preimageSet Ω U :=
  (shiftPreimage Ω U m n z).2

private lemma extendSection_eq (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (f : structureRing Ω U) (z : Fin 2 → ℂ) (hz : z ∈ preimageSet Ω U) :
    extendSection Ω U f (quotMap Ω z) = f.1 ⟨z, hz⟩ :=
  @dif_pos (z ∈ preimageSet Ω U) (Classical.propDecidable _) hz ℂ
    (fun h => f.1 ⟨z, h⟩) (fun _ => 0)

private lemma toGerm_resRing (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U)
    (x : AbelianSurface Ω) (hx : x ∈ V) (f : structureRing Ω U) :
    toGerm Ω V x hx (resRing Ω h f) = toGerm Ω U x (h hx) f :=
  show (extendSection Ω V (resRing Ω h f) : Filter.Germ (nhds x) ℂ) =
      (extendSection Ω U f : Filter.Germ (nhds x) ℂ) from
  Filter.Germ.coe_eq.mpr
    (Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun y =>
      Quotient.inductionOn y fun z hz =>
        (extendSection_eq Ω V (resRing Ω h f) z hz).trans
          (extendSection_eq Ω U f z (h hz)).symm)

private lemma gluedPreimageFun_eq (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω))
    (hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (sf : ∀ i, preimageSet Ω (cover i) → ℂ)
    (hcompat : ∀ i j (z : preimageSet Ω (cover i ⊓ cover j)),
      sf i ⟨z.1, z.2.1⟩ = sf j ⟨z.1, z.2.2⟩)
    (hle : ∀ i, cover i ≤ U) (i : ι) (z : preimageSet Ω (cover i)) :
    gluedPreimageFun Ω cover hcov sf ⟨z.1, hle i z.2⟩ = sf i z :=
  let hex : ∃ j, quotMap Ω z.1 ∈ (cover j : Set (AbelianSurface Ω)) :=
    Set.mem_iUnion.mp (hcov (hle i z.2))
  hcompat (Classical.choose hex) i ⟨z.1, ⟨Classical.choose_spec hex, z.2⟩⟩

private lemma gluedPreimageFun_holo (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω))
    (hle : ∀ i, cover i ≤ U)
    (hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (sf : ∀ i, preimageSet Ω (cover i) → ℂ)
    (hholo : ∀ i, IsHolomorphicOnPreimage Ω (cover i) (sf i))
    (hcompat : ∀ i j (z : preimageSet Ω (cover i ⊓ cover j)),
      sf i ⟨z.1, z.2.1⟩ = sf j ⟨z.1, z.2.2⟩) :
    IsHolomorphicOnPreimage Ω U (gluedPreimageFun Ω cover hcov sf) :=
  (gluedHolomorphicFun Ω cover hle hcov sf hholo hcompat).2.1

/-! ### Section 1: The genus-2 Jacobian period matrix `Ω₀ = (i / √3) [[2, 1], [1, 2]]` -/

private noncomputable def omega0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ) * I / (Real.sqrt 3 : ℂ), I / (Real.sqrt 3 : ℂ);
     I / (Real.sqrt 3 : ℂ), (2 : ℂ) * I / (Real.sqrt 3 : ℂ)]

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 :=
  ne_of_gt sqrt3_pos

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma csqrt3_ne_zero : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr sqrt3_ne_zero

private lemma omega0_isSymm : omega0.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma omega0_im_entry (i j : Fin 2) :
    (omega0.map Complex.im) i j = (if i = j then (2 : ℝ) else 1) / Real.sqrt 3 := by
  have hinv : Real.sqrt 3 * 3⁻¹ = (Real.sqrt 3)⁻¹ := by
    field_simp [sqrt3_ne_zero]; exact sqrt3_sq
  fin_cases i <;> fin_cases j <;> simp [omega0, div_eq_mul_inv, hinv]

private lemma omega0_im_posDef : (omega0.map Complex.im).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [omega0]
  · intro v hv
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i => by fin_cases i <;> simp [h])
    have hval : dotProduct (star v) ((omega0.map Complex.im).mulVec v) =
        ((v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2) / Real.sqrt 3 := by
      have h00 := omega0_im_entry 0 0
      have h01 := omega0_im_entry 0 1
      have h10 := omega0_im_entry 1 0
      have h11 := omega0_im_entry 1 1
      simp only [Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero] at h00 h01 h10 h11
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Fin.isValue, h00, h01, h10, h11]
      ring
    rw [hval]
    apply div_pos _ sqrt3_pos
    rcases hne with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity

private lemma mod4_quad_impossible (u1 u2 v1 v2 : ℤ)
    (hA : (u1 + u2 - v1 + v2 - 1) % 4 = 0)
    (hB : (v1 + v2 - u1 + u2 - 1) % 4 = 0)
    (hQ : (u1 * (u1 + 1) + 3 * (v1 * (v1 + 1)) - 3 * (u2 * (u2 + 1)) -
      v2 * (v2 + 1)) % 4 = 0) : False := by
  have hdiff : (u1 - v1) % 2 = 0 := by omega
  have hsum : (u2 + v2 - 1) % 2 = 0 := by omega
  obtain ⟨e, he⟩ : ∃ e : ℤ, u1 = v1 + 2 * e := ⟨(u1 - v1) / 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ℤ, u2 = v2 + 1 + 2 * f := ⟨(u2 - v2 - 1) / 2, by omega⟩
  have hef : (e + f + v2) % 2 = 0 := by omega
  have h1 : (u1 * (u1 + 1) + 3 * (v1 * (v1 + 1))) % 4 = (2 * e) % 4 := by
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self v1
    have : u1 * (u1 + 1) + 3 * (v1 * (v1 + 1)) =
        4 * (2 * m + e ^ 2 + e * v1) + 2 * e := by rw [he]; linarith
    omega
  have h2 : (3 * (u2 * (u2 + 1)) + v2 * (v2 + 1)) % 4 = (2 * (f + 1 - v2)) % 4 := by
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self v2
    have : 3 * (u2 * (u2 + 1)) + v2 * (v2 + 1) =
        4 * (2 * m + 3 * f ^ 2 + 3 * f * v2 + 4 * f + 2 * v2 + 1) + 2 * (f + 1 - v2) := by
      rw [hf]; linarith
    omega
  have h3 : (2 * (e - f + v2 - 1)) % 4 = 0 := by omega
  omega

private lemma mod16_no_solution (ap am cp cm K dp dm bp bm R _a₁ b₁ _c₁ d₁ : ℤ)
    (_hR : R % 2 = 1)
    (hd : dp - dm = 2 * d₁) (hb : bp - bm = 2 * b₁)
    (hN1 : ap ^ 2 + 3 * cp ^ 2 = 4 * R)
    (hN2 : 3 * am ^ 2 + cm ^ 2 = 4 * R)
    (hdp : ap - K * cp = 4 * R * dp)
    (hdm : 3 * am - K * cm = 4 * R * dm)
    (hbp : -3 * cp - K * ap = 4 * R * bp)
    (hbm : -cm - K * am = 4 * R * bm)
    (hap : ap % 2 = 1) (hcp : cp % 2 = 1)
    (ham : am % 2 = 1) (hcm : cm % 2 = 1) : False := by
  obtain ⟨u1, rfl⟩ : ∃ u, ap = 2 * u + 1 := ⟨ap / 2, by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u, am = 2 * u + 1 := ⟨am / 2, by omega⟩
  obtain ⟨v1, rfl⟩ : ∃ v, cp = 2 * v + 1 := ⟨cp / 2, by omega⟩
  obtain ⟨v2, rfl⟩ : ∃ v, cm = 2 * v + 1 := ⟨cm / 2, by omega⟩
  have hK : K % 2 = 1 := by
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := Int.even_or_odd K
    · exfalso
      have h1 : 2 * u1 + 1 - (q + q) * (2 * v1 + 1) = 4 * (R * dp) := by linear_combination hdp
      have h2 : 2 * (u1 - q * (2 * v1 + 1) - 2 * (R * dp)) + 1 = 0 := by linarith
      omega
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, K = 2 * k + 1 := ⟨K / 2, by omega⟩
  have hq : u1 * (u1 + 1) + 3 * (v1 * (v1 + 1)) - 3 * (u2 * (u2 + 1)) - v2 * (v2 + 1) = 0 := by
    have : 4 * (u1 * (u1 + 1) + 3 * (v1 * (v1 + 1)) - 3 * (u2 * (u2 + 1)) -
        v2 * (v2 + 1)) = 0 := by linear_combination hN1 - hN2
    omega
  have hd4 : u1 - 3 * u2 - 1 - (2 * k + 1) * (v1 - v2) = 4 * (R * d₁) := by
    have : 2 * (u1 - 3 * u2 - 1 - (2 * k + 1) * (v1 - v2) - 4 * (R * d₁)) = 0 := by
      linear_combination hdp - hdm + 4 * R * hd
    omega
  have hb4 : -3 * v1 + v2 - 1 - (2 * k + 1) * (u1 - u2) = 4 * (R * b₁) := by
    have : 2 * (-3 * v1 + v2 - 1 - (2 * k + 1) * (u1 - u2) - 4 * (R * b₁)) = 0 := by
      linear_combination hbp - hbm + 4 * R * hb
    omega
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk0 | hk1
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have hA : u1 + u2 - v1 + v2 - 1 = 4 * (R * d₁ + m * (v1 - v2) + u2) := by linarith
    have hB : v1 + v2 - u1 + u2 - 1 = 4 * (R * b₁ + m * (u1 - u2) + v1) := by linarith
    exact mod4_quad_impossible u1 u2 v1 v2 (by omega) (by omega) (by rw [hq]; rfl)
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hA : u1 + u2 - (-v1 - 1) + (-v2 - 1) - 1 =
        4 * (R * d₁ + (m + 1) * (v1 - v2) + u2) := by linarith
    have hB : (-v1 - 1) + (-v2 - 1) - u1 + u2 - 1 =
        4 * (-R * b₁ - (m + 1) * (u1 - u2) - v1 - 1) := by linarith
    have hq' : u1 * (u1 + 1) + 3 * ((-v1 - 1) * (-v1 - 1 + 1)) - 3 * (u2 * (u2 + 1)) -
        (-v2 - 1) * (-v2 - 1 + 1) = 0 := by linarith
    exact mod4_quad_impossible u1 u2 (-v1 - 1) (-v2 - 1)
      (by omega) (by omega) (by rw [hq']; rfl)

private lemma rcast_eq_int {a b c d e : ℤ}
    (h : (a : ℝ) * (b : ℝ) = (c : ℝ) - (d : ℝ) * (e : ℝ)) : c - d * e = a * b :=
  Int.cast_injective (α := ℝ) (by push_cast; exact h.symm)

private lemma rcast_eq_int_neg {a b c d e : ℤ}
    (h : (a : ℝ) * (b : ℝ) = -(c : ℝ) - (d : ℝ) * (e : ℝ)) : -c - d * e = a * b :=
  Int.cast_injective (α := ℝ) (by push_cast; exact h.symm)

private lemma rcast_eq_int_pos3 {a b c d e : ℤ}
    (h : (a : ℝ) * (b : ℝ) = 3 * (c : ℝ) - (d : ℝ) * (e : ℝ)) : 3 * c - d * e = a * b :=
  Int.cast_injective (α := ℝ) (by push_cast; exact h.symm)

private lemma rcast_eq_int_neg3 {a b c d e : ℤ}
    (h : (a : ℝ) * (b : ℝ) = -3 * (c : ℝ) - (d : ℝ) * (e : ℝ)) : -3 * c - d * e = a * b :=
  Int.cast_injective (α := ℝ) (by push_cast; exact h.symm)

private lemma sp4_parity_contradiction
    (ap am bp bm cp cm dp dm M K a10 b10 c10 d10 : ℤ)
    (hdet : ap * dp - bp * cp = 1)
    (hM_ap : M = ap ^ 2 + 3 * cp ^ 2)
    (hM_eq : 3 * am ^ 2 + cm ^ 2 = ap ^ 2 + 3 * cp ^ 2)
    (hdp_eq : ap - K * cp = M * dp)
    (hdm_eq : 3 * am - K * cm = M * dm)
    (hbp_eq : -3 * cp - K * ap = M * bp)
    (hbm_eq : -cm - K * am = M * bm)
    (ha_par : ap - am = 2 * a10)
    (hc_par : cp - cm = 2 * c10)
    (hd_par : dp - dm = 2 * d10)
    (hb_par : bp - bm = 2 * b10) : False := by
  have hap_odd : ap % 2 = 1 := by
    by_contra h
    have hap0 : ap % 2 = 0 := by omega
    have ham0 : am % 2 = 0 := by omega
    have hcp1 : cp % 2 = 1 := by
      by_contra h'
      obtain ⟨j1, hj1⟩ : ∃ j, ap = 2 * j := ⟨ap / 2, by omega⟩
      obtain ⟨j2, hj2⟩ : ∃ j, cp = 2 * j := ⟨cp / 2, by omega⟩
      have hdet0 : ap * dp - bp * cp = 2 * (j1 * dp - bp * j2) := by
        rw [hj1, hj2]; ring
      omega
    have hcm1 : cm % 2 = 1 := by omega
    obtain ⟨j1, hj1⟩ : ∃ j, ap = 2 * j := ⟨ap / 2, by omega⟩
    obtain ⟨j2, hj2⟩ : ∃ j, am = 2 * j := ⟨am / 2, by omega⟩
    obtain ⟨j3, hj3⟩ : ∃ j, cp = 2 * j + 1 := ⟨cp / 2, by omega⟩
    obtain ⟨j4, hj4⟩ : ∃ j, cm = 2 * j + 1 := ⟨cm / 2, by omega⟩
    have hmod : ap ^ 2 + 3 * cp ^ 2 = 3 * am ^ 2 + cm ^ 2 := hM_eq.symm
    rw [hj1, hj2, hj3, hj4] at hmod
    have : 4 * (j1 ^ 2 + 3 * j3 ^ 2 + 3 * j3 - 3 * j2 ^ 2 - j4 ^ 2 - j4) + 2 = 0 := by
      linarith
    omega
  have hcp_odd : cp % 2 = 1 := by
    by_contra h
    have hcp0 : cp % 2 = 0 := by omega
    have hcm0 : cm % 2 = 0 := by omega
    have ham1 : am % 2 = 1 := by omega
    obtain ⟨j1, hj1⟩ : ∃ j, ap = 2 * j + 1 := ⟨ap / 2, by omega⟩
    obtain ⟨j2, hj2⟩ : ∃ j, am = 2 * j + 1 := ⟨am / 2, by omega⟩
    obtain ⟨j3, hj3⟩ : ∃ j, cp = 2 * j := ⟨cp / 2, by omega⟩
    obtain ⟨j4, hj4⟩ : ∃ j, cm = 2 * j := ⟨cm / 2, by omega⟩
    have hmod : ap ^ 2 + 3 * cp ^ 2 = 3 * am ^ 2 + cm ^ 2 := hM_eq.symm
    rw [hj1, hj2, hj3, hj4] at hmod
    have : 4 * (j1 ^ 2 + j1 + 3 * j3 ^ 2 - 3 * j2 ^ 2 - 3 * j2 - j4 ^ 2) - 2 = 0 := by
      linarith
    omega
  have hM_mod8 : M % 8 = 4 := by
    obtain ⟨j1, hj1⟩ : ∃ j, ap = 2 * j + 1 := ⟨ap / 2, by omega⟩
    obtain ⟨j3, hj3⟩ : ∃ j, cp = 2 * j + 1 := ⟨cp / 2, by omega⟩
    rcases Int.even_mul_succ_self j1 with ⟨e1, he1⟩
    rcases Int.even_mul_succ_self j3 with ⟨e3, he3⟩
    have : M = 8 * (e1 + 3 * e3) + 4 := by
      rw [hM_ap, hj1, hj3]; linarith
    omega
  obtain ⟨R, hMR⟩ : ∃ R : ℤ, M = 4 * R := ⟨M / 4, by omega⟩
  have hR_odd : R % 2 = 1 := by omega
  exact mod16_no_solution ap am cp cm K dp dm bp bm R a10 b10 c10 d10
    hR_odd hd_par hb_par (hM_ap.symm.trans hMR) (hM_eq.trans (hM_ap.symm.trans hMR))
    (hdp_eq.trans (by rw [hMR, mul_assoc])) (hdm_eq.trans (by rw [hMR, mul_assoc]))
    (hbp_eq.trans (by rw [hMR, mul_assoc])) (hbm_eq.trans (by rw [hMR, mul_assoc]))
    hap_odd hcp_odd (by omega) (by omega)

private lemma omega0_not_sp4_product : ¬ IsSp4EquivalentToProduct omega0 := by
  rintro ⟨τ₁, τ₂, hτ₁, _, A, B, C, D, hsymp, heq⟩
  have hADBC : A 0 0 * D 0 0 + A 1 0 * D 1 0 - C 0 0 * B 0 0 - C 1 0 * B 1 0 = 1 := by
    have h0 := congr_arg (fun M => M (Sum.inl 0) (Sum.inr 0)) hsymp
    simp [symplecticForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_apply, Fin.sum_univ_two] at h0
    linarith
  have he0 : ((2 : ℂ) * I / (Real.sqrt 3 : ℂ)) * ((C 0 0 : ℂ) * τ₁ + (D 0 0 : ℂ)) +
      (I / (Real.sqrt 3 : ℂ)) * ((C 1 0 : ℂ) * τ₁ + (D 1 0 : ℂ)) =
      (A 0 0 : ℂ) * τ₁ + (B 0 0 : ℂ) := by
    have h := congr_arg (fun M => M 0 0) heq
    simpa [omega0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] using h
  have he1 : (I / (Real.sqrt 3 : ℂ)) * ((C 0 0 : ℂ) * τ₁ + (D 0 0 : ℂ)) +
      ((2 : ℂ) * I / (Real.sqrt 3 : ℂ)) * ((C 1 0 : ℂ) * τ₁ + (D 1 0 : ℂ)) =
      (A 1 0 : ℂ) * τ₁ + (B 1 0 : ℂ) := by
    have h := congr_arg (fun M => M 1 0) heq
    simpa [omega0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] using h
  set s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := sqrt3_pos
  have hs_ne : s ≠ 0 := sqrt3_ne_zero
  have hs_sq : s ^ 2 = 3 := sqrt3_sq
  have hcs_ne : (s : ℂ) ≠ 0 := csqrt3_ne_zero
  set ap : ℤ := A 0 0 + A 1 0
  set am : ℤ := A 0 0 - A 1 0
  set bp : ℤ := B 0 0 + B 1 0
  set bm : ℤ := B 0 0 - B 1 0
  set cp : ℤ := C 0 0 + C 1 0
  set cm : ℤ := C 0 0 - C 1 0
  set dp : ℤ := D 0 0 + D 1 0
  set dm : ℤ := D 0 0 - D 1 0
  have hplus_c : (3 : ℂ) * I * ((cp : ℂ) * τ₁ + (dp : ℂ)) =
      (s : ℂ) * ((ap : ℂ) * τ₁ + (bp : ℂ)) := by
    have hsum := congr_arg₂ (· + ·) he0 he1
    push_cast [ap, bp, cp, dp]
    field_simp [hcs_ne] at hsum
    linear_combination hsum
  have hminus_c : I * ((cm : ℂ) * τ₁ + (dm : ℂ)) =
      (s : ℂ) * ((am : ℂ) * τ₁ + (bm : ℂ)) := by
    have hdiff := congr_arg₂ (· - ·) he0 he1
    push_cast [am, bm, cm, dm]
    field_simp [hcs_ne] at hdiff
    linear_combination hdiff
  set x : ℝ := τ₁.re
  set y : ℝ := τ₁.im
  have hpr : -3 * ((cp : ℝ) * y) = s * ((ap : ℝ) * x + (bp : ℝ)) := by
    have h := congr_arg Complex.re hplus_c
    change ((3 : ℂ) * I * ((cp : ℂ) * τ₁ + (dp : ℂ))).re =
      ((s : ℂ) * ((ap : ℂ) * τ₁ + (bp : ℂ))).re at h
    simp at h; dsimp only [x, y]; linarith
  have hpi : 3 * ((cp : ℝ) * x + (dp : ℝ)) = s * ((ap : ℝ) * y) := by
    have h := congr_arg Complex.im hplus_c
    change ((3 : ℂ) * I * ((cp : ℂ) * τ₁ + (dp : ℂ))).im =
      ((s : ℂ) * ((ap : ℂ) * τ₁ + (bp : ℂ))).im at h
    simp at h; dsimp only [x, y]; linarith
  have hmr : -((cm : ℝ) * y) = s * ((am : ℝ) * x + (bm : ℝ)) := by
    have h := congr_arg Complex.re hminus_c
    change (I * ((cm : ℂ) * τ₁ + (dm : ℂ))).re =
      ((s : ℂ) * ((am : ℂ) * τ₁ + (bm : ℂ))).re at h
    simp at h; dsimp only [x, y]; linarith
  have hmi : (cm : ℝ) * x + (dm : ℝ) = s * ((am : ℝ) * y) := by
    have h := congr_arg Complex.im hminus_c
    change (I * ((cm : ℂ) * τ₁ + (dm : ℂ))).im =
      ((s : ℂ) * ((am : ℂ) * τ₁ + (bm : ℂ))).im at h
    simp at h; dsimp only [x, y]; linarith
  set sp : ℤ := ap * dp - bp * cp
  set sm : ℤ := am * dm - bm * cm
  have hsp_sm : sp + sm = 2 := by
    have : sp + sm = 2 * (A 0 0 * D 0 0 + A 1 0 * D 1 0 - C 0 0 * B 0 0 - C 1 0 * B 1 0) := by
      dsimp only [sp, sm, ap, am, bp, bm, cp, cm, dp, dm]; ring
    linarith
  have hsp_val : (sp : ℝ) * s = ((ap : ℝ) ^ 2 + 3 * (cp : ℝ) ^ 2) * y := by
    have h : (3 : ℝ) * ((sp : ℝ) * s) = (s ^ 2 * (ap : ℝ) ^ 2 + 9 * (cp : ℝ) ^ 2) * y := by
      have hsp' : (sp : ℝ) = (ap : ℝ) * (dp : ℝ) - (bp : ℝ) * (cp : ℝ) := by
        dsimp only [sp]; push_cast; rfl
      rw [hsp']
      linear_combination s * (ap : ℝ) * hpi + 3 * (cp : ℝ) * hpr
    rw [hs_sq] at h; linarith
  have hsm_val : (sm : ℝ) * s = (3 * (am : ℝ) ^ 2 + (cm : ℝ) ^ 2) * y := by
    have h : s * (sm : ℝ) = (s ^ 2 * (am : ℝ) ^ 2 + (cm : ℝ) ^ 2) * y := by
      have hsm' : (sm : ℝ) = (am : ℝ) * (dm : ℝ) - (bm : ℝ) * (cm : ℝ) := by
        dsimp only [sm]; push_cast; rfl
      rw [hsm']
      linear_combination s * (am : ℝ) * hmi + (cm : ℝ) * hmr
    rw [hs_sq] at h; linarith
  have hsp_nn : 0 ≤ sp := by
    have : (0 : ℝ) ≤ (sp : ℝ) * s := by rw [hsp_val]; positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this hs_pos
  have hsm_nn : 0 ≤ sm := by
    have : (0 : ℝ) ≤ (sm : ℝ) * s := by rw [hsm_val]; positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this hs_pos
  have hsp_ne0 : sp ≠ 0 := by
    intro h0
    have hnorm : (ap : ℝ) ^ 2 + 3 * (cp : ℝ) ^ 2 = 0 := by
      have : ((ap : ℝ) ^ 2 + 3 * (cp : ℝ) ^ 2) * y = 0 := by
        rw [← hsp_val, h0]; simp
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hτ₁)
    have hap0 : ap = 0 := Int.cast_eq_zero.mp
      (by nlinarith [sq_nonneg (ap : ℝ), sq_nonneg (cp : ℝ)] : (ap : ℝ) = 0)
    have hcp0 : cp = 0 := Int.cast_eq_zero.mp
      (by nlinarith [sq_nonneg (ap : ℝ), sq_nonneg (cp : ℝ)] : (cp : ℝ) = 0)
    have hbp0 : bp = 0 := by
      have : s * (bp : ℝ) = 0 := by
        have h1 : (ap : ℝ) = 0 := by exact_mod_cast hap0
        have h2 : (cp : ℝ) = 0 := by exact_mod_cast hcp0
        rw [h1, h2] at hpr hpi; linarith
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs_ne)
    have hdp0 : dp = 0 := by
      have : (dp : ℝ) = 0 := by
        have h1 : (ap : ℝ) = 0 := by exact_mod_cast hap0
        have h2 : (cp : ℝ) = 0 := by exact_mod_cast hcp0
        rw [h1, h2] at hpi; linarith
      exact Int.cast_eq_zero.mp this
    have h2 : 2 * (A 0 0 * D 0 0 - C 0 0 * B 0 0) = 1 := by
      have hA : A 1 0 = -A 0 0 := by omega
      have hB : B 1 0 = -B 0 0 := by omega
      have hC : C 1 0 = -C 0 0 := by omega
      have hD : D 1 0 = -D 0 0 := by omega
      rw [hA, hB, hC, hD] at hADBC; linarith
    omega
  have hsm_ne0 : sm ≠ 0 := by
    intro h0
    have hnorm : 3 * (am : ℝ) ^ 2 + (cm : ℝ) ^ 2 = 0 := by
      have : (3 * (am : ℝ) ^ 2 + (cm : ℝ) ^ 2) * y = 0 := by
        rw [← hsm_val, h0]; simp
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hτ₁)
    have ham0 : am = 0 := Int.cast_eq_zero.mp
      (by nlinarith [sq_nonneg (am : ℝ), sq_nonneg (cm : ℝ)] : (am : ℝ) = 0)
    have hcm0 : cm = 0 := Int.cast_eq_zero.mp
      (by nlinarith [sq_nonneg (am : ℝ), sq_nonneg (cm : ℝ)] : (cm : ℝ) = 0)
    have hbm0 : bm = 0 := by
      have : s * (bm : ℝ) = 0 := by
        have h1 : (am : ℝ) = 0 := by exact_mod_cast ham0
        have h2 : (cm : ℝ) = 0 := by exact_mod_cast hcm0
        rw [h1, h2] at hmr hmi; linarith
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs_ne)
    have hdm0 : dm = 0 := by
      have : (dm : ℝ) = 0 := by
        have h1 : (am : ℝ) = 0 := by exact_mod_cast ham0
        have h2 : (cm : ℝ) = 0 := by exact_mod_cast hcm0
        rw [h1, h2] at hmi; linarith
      exact Int.cast_eq_zero.mp this
    have h2 : 2 * (A 0 0 * D 0 0 - C 0 0 * B 0 0) = 1 := by
      have hA : A 1 0 = A 0 0 := by omega
      have hB : B 1 0 = B 0 0 := by omega
      have hC : C 1 0 = C 0 0 := by omega
      have hD : D 1 0 = D 0 0 := by omega
      rw [hA, hB, hC, hD] at hADBC; linarith
    omega
  have hsp1 : sp = 1 := by omega
  have hsm1 : sm = 1 := by omega
  set M : ℤ := ap ^ 2 + 3 * cp ^ 2
  have hMR_cast : (M : ℝ) = (ap : ℝ) ^ 2 + 3 * (cp : ℝ) ^ 2 := by dsimp only [M]; push_cast; rfl
  have hMy : (M : ℝ) * y = s := by
    rw [hMR_cast, ← hsp_val, hsp1]; simp
  have hM_eq : 3 * am ^ 2 + cm ^ 2 = M := by
    have h1 : (3 * (am : ℝ) ^ 2 + (cm : ℝ) ^ 2) * y = (M : ℝ) * y := by
      rw [hMy, ← hsm_val, hsm1]; simp
    have h2 : ((3 * am ^ 2 + cm ^ 2 : ℤ) : ℝ) = (M : ℝ) := by
      push_cast; exact mul_right_cancel₀ (ne_of_gt hτ₁) h1
    exact Int.cast_injective h2
  set K : ℤ := -(ap * bp + 3 * cp * dp)
  have hKR_cast : (K : ℝ) = -((ap : ℝ) * (bp : ℝ) + 3 * (cp : ℝ) * (dp : ℝ)) := by
    dsimp only [K]; push_cast; rfl
  clear hplus_c hminus_c he0 he1 hsymp heq
  have hMx : (M : ℝ) * x = (K : ℝ) := by
    have h : s * ((M : ℝ) * x - (K : ℝ)) = 0 := by
      rw [hMR_cast, hKR_cast]
      linear_combination -(ap : ℝ) * hpr + s * (cp : ℝ) * hpi +
        (ap : ℝ) * (cp : ℝ) * y * hs_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs_ne)
  have hdp_r : (M : ℝ) * (dp : ℝ) = (ap : ℝ) - (K : ℝ) * (cp : ℝ) := by
    have h : (3 : ℝ) * ((M : ℝ) * (dp : ℝ) - ((ap : ℝ) - (K : ℝ) * (cp : ℝ))) = 0 := by
      linear_combination (M : ℝ) * hpi - (3 : ℝ) * (cp : ℝ) * hMx +
        s * (ap : ℝ) * hMy + (ap : ℝ) * hs_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hbp_r : (M : ℝ) * (bp : ℝ) = -3 * (cp : ℝ) - (K : ℝ) * (ap : ℝ) := by
    have h : s * ((M : ℝ) * (bp : ℝ) - (-3 * (cp : ℝ) - (K : ℝ) * (ap : ℝ))) = 0 := by
      linear_combination -(M : ℝ) * hpr - s * (ap : ℝ) * hMx - (3 : ℝ) * (cp : ℝ) * hMy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs_ne)
  have hdm_r : (M : ℝ) * (dm : ℝ) = 3 * (am : ℝ) - (K : ℝ) * (cm : ℝ) := sub_eq_zero.mp (by
    linear_combination (M : ℝ) * hmi - (cm : ℝ) * hMx + s * (am : ℝ) * hMy +
      (am : ℝ) * hs_sq)
  have hbm_r : (M : ℝ) * (bm : ℝ) = -(cm : ℝ) - (K : ℝ) * (am : ℝ) := by
    have h : s * ((M : ℝ) * (bm : ℝ) - (-(cm : ℝ) - (K : ℝ) * (am : ℝ))) = 0 := by
      linear_combination -(M : ℝ) * hmr - s * (am : ℝ) * hMx - (cm : ℝ) * hMy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs_ne)
  have hdp_eq : ap - K * cp = M * dp := rcast_eq_int hdp_r
  have hbp_eq : -3 * cp - K * ap = M * bp := rcast_eq_int_neg3 hbp_r
  have hdm_eq : 3 * am - K * cm = M * dm := rcast_eq_int_pos3 hdm_r
  have hbm_eq : -cm - K * am = M * bm := rcast_eq_int_neg hbm_r
  have ha_par : ap - am = 2 * A 1 0 := by simp only [ap, am]; ring
  have hc_par : cp - cm = 2 * C 1 0 := by simp only [cp, cm]; ring
  have hd_par : dp - dm = 2 * D 1 0 := by simp only [dp, dm]; ring
  have hb_par : bp - bm = 2 * B 1 0 := by simp only [bp, bm]; ring
  exact sp4_parity_contradiction ap am bp bm cp cm dp dm M K (A 1 0) (B 1 0) (C 1 0) (D 1 0)
    hsp1 rfl hM_eq hdp_eq hdm_eq hbp_eq hbm_eq ha_par hc_par hd_par hb_par

private lemma omega0_isGenusTwoJacobian : IsGenusTwoJacobianPeriod omega0 :=
  ⟨⟨omega0_isSymm, omega0_im_posDef⟩, omega0_not_sp4_product⟩

/-! ### Section 2: One-dimensional Jacobi theta function and exact simple zeros -/

private noncomputable def thetaTerm (t : ℝ) (k : ℤ) (u : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * t * (k : ℝ) ^ 2 : ℝ) + 2 * (Real.pi : ℂ) * I * (k : ℂ) * u)

private noncomputable def theta1D (t : ℝ) (u : ℂ) : ℂ :=
  ∑' k : ℤ, thetaTerm t k u

private lemma norm_thetaTerm (t : ℝ) (k : ℤ) (u : ℂ) :
    ‖thetaTerm t k u‖ = Real.exp (-Real.pi * t * (k : ℝ) ^ 2 - 2 * Real.pi * (k : ℝ) * u.im) := by
  rw [thetaTerm, Complex.norm_exp]
  congr 1
  have h1 : ((-(Real.pi * t * (k : ℝ) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * I * (k : ℂ) * u).re =
      -(Real.pi * t * (k : ℝ) ^ 2) + (2 * (Real.pi : ℂ) * I * (k : ℂ) * u).re := by
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  rw [h1]
  have h2 : (2 * (Real.pi : ℂ) * I * (k : ℂ) * u).re = -2 * Real.pi * (k : ℝ) * u.im := by
    simp [mul_assoc]
  rw [h2]; ring

private lemma summable_thetaBound (t B : ℝ) (ht : 0 < t) :
    Summable (fun k : ℤ =>
      Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B)) := by
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  set c : ℝ := Real.pi * t / 2
  have hc : 0 < c := half_pos hpt
  have hgeom : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ =>
      Real.exp (-Real.pi * t * (n : ℝ) ^ 2 + 2 * Real.pi * (n : ℝ) * B)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Real.pi * |B| + c) / (Real.pi * t))
    refine Summable.of_norm_bounded_eventually_nat hgeom
      (eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
    have hkey : 2 * Real.pi * |B| + c ≤ Real.pi * t * (n : ℝ) := by
      have := (div_lt_iff₀ hpt).mp hN
      nlinarith
    have hB : (n : ℝ) * B ≤ (n : ℝ) * |B| :=
      mul_le_mul_of_nonneg_left (le_abs_self B) (by linarith)
    nlinarith [Real.pi_pos]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => ?_, hnat.congr fun n => ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_derivBound (t B : ℝ) (ht : 0 < t) :
    Summable (fun k : ℤ =>
      2 * Real.pi * |(k : ℝ)| *
        Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B)) := by
  have h := summable_thetaBound t (B + 1) ht
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  have hle : 2 * Real.pi * |(k : ℝ)| ≤ Real.exp (2 * Real.pi * |(k : ℝ)|) :=
    le_trans (by linarith) (Real.add_one_le_exp (2 * Real.pi * |(k : ℝ)|))
  calc 2 * Real.pi * |(k : ℝ)| *
        Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B)
      ≤ Real.exp (2 * Real.pi * |(k : ℝ)|) *
        Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * (B + 1)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma norm_thetaTerm_le (t B : ℝ) (k : ℤ) {u : ℂ} (hu : |u.im| ≤ B) :
    ‖thetaTerm t k u‖ ≤
      Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B) := by
  rw [norm_thetaTerm]
  apply Real.exp_le_exp.mpr
  have h1 : -((k : ℝ) * u.im) ≤ |(k : ℝ)| * |u.im| := by
    rw [← abs_mul]; exact neg_le_abs ((k : ℝ) * u.im)
  have h2 : |(k : ℝ)| * |u.im| ≤ |(k : ℝ)| * B :=
    mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  nlinarith [Real.pi_pos]

private lemma summable_thetaTerm (t : ℝ) (ht : 0 < t) (u : ℂ) :
    Summable (fun k : ℤ => thetaTerm t k u) :=
  Summable.of_norm_bounded (summable_thetaBound t |u.im| ht)
    (fun k => norm_thetaTerm_le t |u.im| k le_rfl)

private lemma hasDerivAt_thetaTerm (t : ℝ) (k : ℤ) (u : ℂ) :
    HasDerivAt (thetaTerm t k)
      ((2 * (Real.pi : ℂ) * I * (k : ℂ)) * thetaTerm t k u) u := by
  unfold thetaTerm
  have hlin : HasDerivAt
      (fun w : ℂ => -(Real.pi * t * (k : ℝ) ^ 2 : ℝ) + 2 * (Real.pi : ℂ) * I * (k : ℂ) * w)
      (2 * (Real.pi : ℂ) * I * (k : ℂ)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * (Real.pi : ℂ) * I * (k : ℂ))).const_add
      (-(Real.pi * t * (k : ℝ) ^ 2 : ℝ) : ℂ)
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_theta1D (t : ℝ) (ht : 0 < t) (u : ℂ) :
    HasDerivAt (theta1D t)
      (∑' k : ℤ, (2 * (Real.pi : ℂ) * I * (k : ℂ)) * thetaTerm t k u) u := by
  set B : ℝ := |u.im| + 1
  have hwB : ∀ w ∈ Metric.ball u 1, |w.im| ≤ B := fun w hw => by
    have h1 : |w.im - u.im| ≤ ‖w - u‖ := Complex.abs_im_le_norm (w - u)
    have h2 : ‖w - u‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h3 : |w.im| - |u.im| ≤ |w.im - u.im| := abs_sub_abs_le_abs_sub _ _
    linarith [show B = |u.im| + 1 from rfl]
  have hd_norm : ∀ (k : ℤ) (w : ℂ), w ∈ Metric.ball u 1 →
      ‖(2 * (Real.pi : ℂ) * I * (k : ℂ)) * thetaTerm t k w‖ ≤
        2 * Real.pi * |(k : ℝ)| *
          Real.exp (-Real.pi * t * (k : ℝ) ^ 2 + 2 * Real.pi * |(k : ℝ)| * B) := by
    intro k w hw
    rw [norm_mul]
    have hc : ‖2 * (Real.pi : ℂ) * I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
      simp [abs_of_pos Real.pi_pos, mul_assoc]
    rw [hc]
    exact mul_le_mul_of_nonneg_left (norm_thetaTerm_le t B k (hwB w hw)) (by positivity)
  set dCLM : ℤ → ℂ → (ℂ →L[ℂ] ℂ) := fun k w =>
    ContinuousLinearMap.toSpanSingleton ℂ ((2 * (Real.pi : ℂ) * I * (k : ℂ)) * thetaTerm t k w)
  have htu : TendstoUniformlyOn
      (fun (s : Finset ℤ) (w : ℂ) => ∑ k ∈ s, dCLM k w)
      (fun w => ∑' k : ℤ, dCLM k w)
      atTop (Metric.ball u 1) :=
    tendstoUniformlyOn_tsum (summable_derivBound t B ht) fun k w hw => by
      simpa [dCLM, norm_smul] using hd_norm k w hw
  have hf : HasFDerivAt (theta1D t) (∑' k : ℤ, dCLM k u) u :=
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball htu
      (fun s w _ => HasFDerivAt.fun_sum fun k _ => (hasDerivAt_thetaTerm t k w).hasFDerivAt)
      (fun w _ => (summable_thetaTerm t ht w).hasSum)
      (Metric.mem_ball_self zero_lt_one)
  have hsum : (∑' k : ℤ, dCLM k u) 1 =
      ∑' k : ℤ, (2 * (Real.pi : ℂ) * I * (k : ℂ)) * thetaTerm t k u := by
    have hs : Summable (fun k : ℤ => dCLM k u) :=
      Summable.of_norm_bounded (summable_derivBound t B ht) fun k => by
        simpa [dCLM, norm_smul] using hd_norm k u (Metric.mem_ball_self zero_lt_one)
    have happ := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum hs
    simpa [dCLM] using happ
  rw [← hsum]; exact hf.hasDerivAt

private lemma differentiable_theta1D (t : ℝ) (ht : 0 < t) :
    Differentiable ℂ (theta1D t) :=
  fun u => (hasDerivAt_theta1D t ht u).differentiableAt

private lemma theta1D_add_one (t : ℝ) (u : ℂ) :
    theta1D t (u + 1) = theta1D t u := by
  unfold theta1D
  congr 1; ext k
  unfold thetaTerm
  have : -(Real.pi * t * (k : ℝ) ^ 2 : ℝ) + 2 * (Real.pi : ℂ) * I * (k : ℂ) * (u + 1) =
      (-(Real.pi * t * (k : ℝ) ^ 2 : ℝ) + 2 * (Real.pi : ℂ) * I * (k : ℂ) * u) +
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma theta1D_neg (t : ℝ) (u : ℂ) :
    theta1D t (-u) = theta1D t u := by
  unfold theta1D
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  congr 1; ext k
  simp only [Equiv.neg_apply, thetaTerm, Int.cast_neg, neg_sq]
  congr 1; ring

private noncomputable def qPoch (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (2 * (j + 1)))

private lemma qPoch_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < qPoch q n :=
  Finset.prod_pos fun j _ => sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))

private lemma qPoch_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qPoch q n ≤ 1 :=
  Finset.prod_le_one (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
    (fun j _ => sub_le_self 1 (by positivity))

private lemma qPoch_succ (q : ℝ) (n : ℕ) :
    qPoch q (n + 1) = qPoch q n * (1 - q ^ (2 * (n + 1))) :=
  Finset.prod_range_succ _ n

private lemma qPoch_antitone {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Antitone (qPoch q) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [qPoch_succ]
  exact mul_le_of_le_one_right (qPoch_pos hq0 hq1 n).le
    (sub_le_self 1 (pow_nonneg hq0.le _))

private lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h2 : Real.exp (-2 * x) * (1 + 2 * x) ≤ 1 := by
    have := Real.add_one_le_exp (2 * x)
    have hmul := mul_le_mul_of_nonneg_left this (Real.exp_pos (-2 * x)).le
    rw [← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero, add_comm] at hmul
    exact hmul
  have h3 : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  nlinarith [Real.exp_pos (-2 * x)]

private lemma exists_qPoch_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : ℝ, 0 < P ∧ Tendsto (qPoch q) atTop (𝓝 P) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, q ^ (2 * (M + 1)) ≤ 1 / 2 := by
    have ht : Tendsto (fun m : ℕ => q ^ (2 * (m + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
        (tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => by omega⟩)
    obtain ⟨M, hM⟩ := ((tendsto_order.mp ht).2 (1 / 2) (by norm_num)).exists
    exact ⟨M, hM.le⟩
  set low : ℝ := qPoch q M * Real.exp (-2 / (1 - q ^ 2))
  have hlow_pos : 0 < low := mul_pos (qPoch_pos hq0 hq1 M) (Real.exp_pos _)
  have hbound : ∀ n : ℕ, low ≤ qPoch q n := by
    intro n
    by_cases hn : n ≤ M
    · exact le_trans (mul_le_of_le_one_right (qPoch_pos hq0 hq1 M).le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))))) (qPoch_antitone hq0 hq1 hn)
    · push Not at hn
      have hsplit : qPoch q n = qPoch q M * ∏ j ∈ Finset.Ico M n, (1 - q ^ (2 * (j + 1))) := by
        unfold qPoch; rw [← Finset.prod_range_mul_prod_Ico _ hn.le]
      rw [hsplit]
      apply mul_le_mul_of_nonneg_left _ (qPoch_pos hq0 hq1 M).le
      calc Real.exp (-2 / (1 - q ^ 2))
          ≤ Real.exp (∑ j ∈ Finset.Ico M n, (-2 * q ^ (2 * (j + 1)))) := by
            apply Real.exp_le_exp.mpr
            have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
            have hsum : ∑ j ∈ Finset.Ico M n, (q ^ 2) ^ (j + 1) ≤ 1 / (1 - q ^ 2) := by
              calc ∑ j ∈ Finset.Ico M n, (q ^ 2) ^ (j + 1)
                  ≤ ∑ j ∈ Finset.range (n + 1), (q ^ 2) ^ j := by
                    have hsub : (Finset.Ico M n).image (· + 1) ⊆ Finset.range (n + 1) := by
                      intro x hx
                      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range] at hx ⊢
                      rcases hx with ⟨j, ⟨_, hj⟩, rfl⟩; omega
                    rw [← Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
                    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ ≤ ∑' j : ℕ, (q ^ 2) ^ j :=
                    (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _
                      (fun _ _ => by positivity)
                _ = 1 / (1 - q ^ 2) := by
                    rw [tsum_geometric_of_lt_one (sq_nonneg q) hq2, one_div]
            have heq : ∑ j ∈ Finset.Ico M n, (-2 * q ^ (2 * (j + 1))) =
                -2 * ∑ j ∈ Finset.Ico M n, (q ^ 2) ^ (j + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [← pow_mul]
            rw [heq, show -2 / (1 - q ^ 2) = -2 * (1 / (1 - q ^ 2)) by ring]
            linarith
        _ = ∏ j ∈ Finset.Ico M n, Real.exp (-2 * q ^ (2 * (j + 1))) := Real.exp_sum _ _
        _ ≤ ∏ j ∈ Finset.Ico M n, (1 - q ^ (2 * (j + 1))) := by
            refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
            have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
            exact one_sub_ge_exp_neg_two (by positivity)
              (le_trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hM)
  have htend := tendsto_atTop_ciInf (qPoch_antitone hq0 hq1) ⟨low, Set.forall_mem_range.mpr hbound⟩
  exact ⟨⨅ n, qPoch q n, lt_of_lt_of_le hlow_pos (le_ciInf hbound), htend⟩

private noncomputable def jtpCoeff (q : ℝ) (N : ℕ) (k : ℤ) : ℝ :=
  if |k| ≤ (N : ℤ) then
    (qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat)) * q ^ (k ^ 2).toNat
  else 0

private lemma jtpCoeff_rec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (k : ℤ)
    (hk1 : -(N : ℤ) ≤ k) (hk2 : k < (N : ℤ)) :
    (1 - q ^ (2 * (N + k + 1).toNat)) * jtpCoeff q N (k + 1) =
      q ^ (2 * k + 1) * (1 - q ^ (2 * (N - k).toNat)) * jtpCoeff q N k := by
  have habs1 : |k + 1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have habs0 : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  simp only [jtpCoeff, if_pos habs1, if_pos habs0]
  set a : ℕ := (N - k - 1).toNat
  set b : ℕ := (N + k).toNat
  have ha1 : (N - (k + 1)).toNat = a := by omega
  have ha0 : (N - k).toNat = a + 1 := by omega
  have hb0 : (N + k).toNat = b := rfl
  have hb1 : (N + (k + 1)).toNat = b + 1 := by omega
  have hb1' : (N + k + 1).toNat = b + 1 := by omega
  rw [ha1, ha0, hb1, hb1', qPoch_succ q a, qPoch_succ q b]
  have hpa : qPoch q a ≠ 0 := ne_of_gt (qPoch_pos hq0 hq1 a)
  have hpb : qPoch q b ≠ 0 := ne_of_gt (qPoch_pos hq0 hq1 b)
  have h1a : 1 - q ^ (2 * (a + 1)) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
  have h1b : 1 - q ^ (2 * (b + 1)) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
  have hqpow : (q ^ ((k + 1) ^ 2).toNat : ℝ) = q ^ (2 * k + 1) * q ^ (k ^ 2).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0.ne']
    congr 1
    rw [Int.toNat_of_nonneg (sq_nonneg _), Int.toNat_of_nonneg (sq_nonneg _)]
    ring
  rw [hqpow]
  field_simp [hpa, hpb, h1a, h1b]

private noncomputable def jtpFinProd (q : ℝ) (N : ℕ) (ζ : ℂ) : ℂ :=
  ∏ m ∈ Finset.range N,
    ((1 + (q : ℂ) ^ (2 * m + 1) * ζ) * (1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹))

private lemma jtpFinProd_shift {q : ℝ} (hq0 : 0 < q) (N : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ((q : ℂ) * ζ + (q : ℂ) ^ (2 * N)) * jtpFinProd q N ((q : ℂ) ^ 2 * ζ) =
      (1 + (q : ℂ) ^ (2 * N + 1) * ζ) * jtpFinProd q N ζ := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  induction N with
  | zero => simp [jtpFinProd, add_comm]
  | succ n ih =>
    simp only [jtpFinProd, Finset.prod_range_succ] at ih ⊢
    have h1 : (1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)) =
        1 + (q : ℂ) ^ (2 * (n + 1) + 1) * ζ := by
      have : (q : ℂ) ^ (2 * (n + 1) + 1) = (q : ℂ) ^ (2 * n + 1) * (q : ℂ) ^ 2 := by
        rw [← pow_add, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega]
      rw [this]; ring
    have h2 : ((q : ℂ) * ζ + (q : ℂ) ^ (2 * (n + 1))) *
        (1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)⁻¹) =
        ((q : ℂ) * ζ + (q : ℂ) ^ (2 * n)) * (1 + (q : ℂ) ^ (2 * n + 1) * ζ⁻¹) := by
      have hq2 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqc
      have hp1 : (q : ℂ) ^ (2 * (n + 1)) = (q : ℂ) ^ (2 * n) * (q : ℂ) ^ 2 := by
        rw [Nat.mul_succ, pow_add]
      have hpb : (q : ℂ) ^ (2 * n + 1) = (q : ℂ) ^ (2 * n) * (q : ℂ) := pow_succ _ _
      rw [hp1, hpb]; field_simp [hζ, hqc, hq2]
    set Pn := ∏ m ∈ Finset.range n,
      ((1 + (q : ℂ) ^ (2 * m + 1) * ((q : ℂ) ^ 2 * ζ)) *
       (1 + (q : ℂ) ^ (2 * m + 1) * ((q : ℂ) ^ 2 * ζ)⁻¹))
    set Qn := ∏ m ∈ Finset.range n,
      ((1 + (q : ℂ) ^ (2 * m + 1) * ζ) * (1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹))
    calc ((q : ℂ) * ζ + (q : ℂ) ^ (2 * (n + 1))) *
          (Pn * ((1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)) *
            (1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)⁻¹)))
        = (((q : ℂ) * ζ + (q : ℂ) ^ (2 * (n + 1))) *
            (1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)⁻¹)) * Pn *
          (1 + (q : ℂ) ^ (2 * n + 1) * ((q : ℂ) ^ 2 * ζ)) := by ring
      _ = (1 + (q : ℂ) ^ (2 * n + 1) * ζ⁻¹) *
          (((q : ℂ) * ζ + (q : ℂ) ^ (2 * n)) * Pn) *
          (1 + (q : ℂ) ^ (2 * (n + 1) + 1) * ζ) := by rw [h2, h1]; ring
      _ = (1 + (q : ℂ) ^ (2 * (n + 1) + 1) * ζ) *
          (Qn * ((1 + (q : ℂ) ^ (2 * n + 1) * ζ) * (1 + (q : ℂ) ^ (2 * n + 1) * ζ⁻¹))) := by
          have ih' : ((q : ℂ) * ζ + (q : ℂ) ^ (2 * n)) * Pn =
              (1 + (q : ℂ) ^ (2 * n + 1) * ζ) * Qn := ih
          rw [ih']; ring

private lemma laurent_poly_coeff_zero {M : ℕ} {a : ℤ → ℂ}
    (h : ∀ ζ : ℂ, ζ ≠ 0 → ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a k * ζ ^ k = 0) :
    ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a k = 0 := by
  set P : Polynomial ℂ := ∑ j ∈ Finset.range (2 * M + 1),
    Polynomial.C (a (j - M : ℤ)) * Polynomial.X ^ j
  have heval : ∀ ζ : ℂ, ζ ≠ 0 → P.eval ζ = 0 := by
    intro ζ hζ
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hmul : ζ ^ M * (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a k * ζ ^ k) = 0 := by
      rw [h ζ hζ, mul_zero]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ) - (M : ℤ))
      (fun j hj => by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun i _ j _ hij => by omega)
      (fun k hk => ⟨(k + M).toNat, by
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega, by
        simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun j _ => ?_)
    rw [← zpow_natCast ζ j, ← zpow_natCast ζ M, mul_left_comm, ← zpow_add₀ hζ]
    congr 2; omega
  have hP0 : P = 0 := by
    by_contra hne
    have hfin : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have hinj : Set.InjOn (fun x : ℝ => (x : ℂ)) (Set.Ioi 0) :=
      Complex.ofReal_injective.injOn
    have hroots : ((fun x : ℝ => (x : ℂ)) '' Set.Ioi (0 : ℝ)) ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact heval (x : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
    exact (hfin.image hinj).not_finite (Set.Finite.subset (Finset.finite_toSet _) hroots)
  intro k hk
  simp only [Finset.mem_Icc] at hk
  set j : ℕ := (k + M).toNat
  have hj : j ∈ Finset.range (2 * M + 1) := by simp only [Finset.mem_range, j]; omega
  have hcoeff := congr_arg (fun Q : Polynomial ℂ => Q.coeff j) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hj, Polynomial.coeff_zero] at hcoeff
  have hjk : (j : ℤ) - (M : ℤ) = k := by simp only [j]; omega
  rwa [hjk] at hcoeff

private lemma jtp_finite {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    jtpFinProd q N ζ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (jtpCoeff q N k : ℂ) * ζ ^ k := by
  have hex : ∀ m : ℕ, ∃ c : ℤ → ℂ, (∀ k : ℤ, (m : ℤ) < |k| → c k = 0) ∧
      c (m : ℤ) = (q : ℂ) ^ (m ^ 2) ∧
      ∀ w : ℂ, w ≠ 0 →
        jtpFinProd q m w = ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), c k * w ^ k := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun k => if k = 0 then 1 else 0,
        fun k hk => if_neg (by rintro rfl; simp at hk),
        by simp, fun _ _ => by simp [jtpFinProd]⟩
    | succ n ih =>
      rcases ih with ⟨c, hsupp, htop, heval⟩
      set r : ℂ := (q : ℂ) ^ (2 * n + 1)
      set d : ℤ → ℂ := fun k => r * c (k - 1) + (1 + r ^ 2) * c k + r * c (k + 1)
      refine ⟨d, fun k hk => ?_, ?_, fun w hw => ?_⟩
      · simp [d, hsupp (k - 1) (by rw [lt_abs] at hk ⊢; omega),
          hsupp k (by rw [lt_abs] at hk ⊢; omega),
          hsupp (k + 1) (by rw [lt_abs] at hk ⊢; omega)]
      · have h1 : c (((n + 1 : ℕ) : ℤ) - 1) = (q : ℂ) ^ (n ^ 2) := by
          convert htop using 2; omega
        have h2 : c ((n + 1 : ℕ) : ℤ) = 0 := hsupp _ (by rw [lt_abs]; left; push_cast; omega)
        have h3 : c (((n + 1 : ℕ) : ℤ) + 1) = 0 := hsupp _ (by rw [lt_abs]; left; push_cast; omega)
        simp only [d, h1, h2, h3, mul_zero, add_zero, r, ← pow_add]
        congr 1; ring
      · rw [jtpFinProd, Finset.prod_range_succ, ← jtpFinProd, heval w hw]
        have hfac : (1 + r * w) * (1 + r * w⁻¹) = r * w + (1 + r ^ 2) + r * w⁻¹ := by
          field_simp [hw]; ring
        rw [hfac]
        set S := Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        set T := Finset.Icc (-(n : ℤ)) (n : ℤ)
        have hs1 : ∑ k ∈ S, r * c (k - 1) * w ^ k = (∑ k ∈ T, c k * w ^ k) * (r * w) := by
          rw [Finset.sum_mul, ← Finset.sum_subset (s₁ := T.image (· + 1))
            (fun x hx => by
              simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx ⊢
              rcases hx with ⟨j, hj, rfl⟩; push_cast; omega)
            (fun x hx hnx => by
              simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx hnx
              have : (n : ℤ) < |x - 1| := by
                rw [lt_abs]; by_contra hc
                exact hnx ⟨x - 1, by omega, by omega⟩
              simp [hsupp _ this])]
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [zpow_add_one₀ hw]; ring
        have hs2 : ∑ k ∈ S, (1 + r ^ 2) * c k * w ^ k =
            (∑ k ∈ T, c k * w ^ k) * (1 + r ^ 2) := by
          have hTS : T ⊆ S := Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega)
          rw [Finset.sum_mul, ← Finset.sum_subset hTS fun x _ hnx => by
            have hx' : (n : ℤ) < |x| := by
              rw [lt_abs]; by_contra hc; exact hnx (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            simp [hsupp x hx']]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hs3 : ∑ k ∈ S, r * c (k + 1) * w ^ k = (∑ k ∈ T, c k * w ^ k) * (r * w⁻¹) := by
          rw [Finset.sum_mul, ← Finset.sum_subset (s₁ := T.image (· - 1))
            (fun x hx => by
              simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx ⊢
              rcases hx with ⟨j, hj, rfl⟩; push_cast; omega)
            (fun x hx hnx => by
              simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx hnx
              have : (n : ℤ) < |x + 1| := by
                rw [lt_abs]; by_contra hc
                exact hnx ⟨x + 1, by omega, by omega⟩
              simp [hsupp _ this])]
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [zpow_sub_one₀ hw]; ring
        have htot : ∑ k ∈ S, d k * w ^ k =
            (∑ k ∈ S, r * c (k - 1) * w ^ k) + (∑ k ∈ S, (1 + r ^ 2) * c k * w ^ k) +
            (∑ k ∈ S, r * c (k + 1) * w ^ k) := by
          simp only [← Finset.sum_add_distrib, d]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [htot, hs1, hs2, hs3]; ring
  rcases hex N with ⟨c, hsupp, htop, heval⟩
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hrec : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      (1 - (q : ℂ) ^ (2 * (N + k + 1).toNat)) * c (k + 1) =
        (q : ℂ) ^ (2 * k + 1) * (1 - (q : ℂ) ^ (2 * (N - k).toNat)) * c k := by
    intro k hk1 hk2
    set S := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
    set T := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hpoly : ∀ w : ℂ, w ≠ 0 →
        ∑ j ∈ S, (((q : ℂ) ^ (2 * j - 1) - (q : ℂ) ^ (2 * N + 1)) * c (j - 1) +
          ((q : ℂ) ^ ((2 * N : ℤ) + 2 * j) - 1) * c j) * w ^ j = 0 := by
      intro w hw
      have hq2w : (q : ℂ) ^ 2 * w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hqc) hw
      have hsh := jtpFinProd_shift hq0 N hw
      rw [heval _ hq2w, heval _ hw] at hsh
      have hsub : T ⊆ S := Finset.Icc_subset_Icc (by omega) (by omega)
      have hsh1 : ∑ j ∈ T, c j * ((q : ℂ) ^ 2 * w) ^ j =
          ∑ j ∈ T, (q : ℂ) ^ (2 * j) * c j * w ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_zpow, ← zpow_natCast (q : ℂ) 2, ← zpow_mul]; push_cast; ring
      rw [hsh1] at hsh
      have ha1 : ∑ j ∈ S, (q : ℂ) ^ (2 * j - 1) * c (j - 1) * w ^ j =
          (q : ℂ) * w * ∑ j ∈ T, (q : ℂ) ^ (2 * j) * c j * w ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := T.image (· + 1))
          (fun x hx => by
            simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx ⊢
            rcases hx with ⟨j, hj, rfl⟩; omega)
          (fun x hx hnx => by
            simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx hnx
            simp [hsupp (x - 1) (by
              rw [lt_abs]; by_contra hc; exact hnx ⟨x - 1, by omega, by omega⟩)])]
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hq' : (q : ℂ) ^ (2 * (j + 1) - 1) = (q : ℂ) * (q : ℂ) ^ (2 * j) := by
          rw [← zpow_one_add₀ hqc]; congr 1; ring
        rw [add_sub_cancel_right, hq', zpow_add_one₀ hw]; ring
      have ha2 : ∑ j ∈ S, (q : ℂ) ^ ((2 * N : ℤ) + 2 * j) * c j * w ^ j =
          (q : ℂ) ^ (2 * N) * ∑ j ∈ T, (q : ℂ) ^ (2 * j) * c j * w ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_subset hsub (fun x hx hnx => by
          simp only [T, S, Finset.mem_Icc] at hx hnx
          simp [hsupp x (by rw [lt_abs]; omega)])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hq' : (q : ℂ) ^ ((2 * N : ℤ) + 2 * j) = (q : ℂ) ^ (2 * N) * (q : ℂ) ^ (2 * j) := by
          rw [← zpow_natCast (q : ℂ) (2 * N), ← zpow_add₀ hqc]; push_cast; rfl
        rw [hq']; ring
      have hb1 : ∑ j ∈ S, c j * w ^ j = ∑ j ∈ T, c j * w ^ j :=
        (Finset.sum_subset hsub fun x hx hnx => by
          simp only [T, S, Finset.mem_Icc] at hx hnx
          simp [hsupp x (by rw [lt_abs]; omega)]).symm
      have hb2 : ∑ j ∈ S, (q : ℂ) ^ (2 * N + 1) * c (j - 1) * w ^ j =
          (q : ℂ) ^ (2 * N + 1) * w * ∑ j ∈ T, c j * w ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := T.image (· + 1))
          (fun x hx => by
            simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx ⊢
            rcases hx with ⟨j, hj, rfl⟩; omega)
          (fun x hx hnx => by
            simp only [T, S, Finset.mem_image, Finset.mem_Icc] at hx hnx
            simp [hsupp (x - 1) (by
              rw [lt_abs]; by_contra hc; exact hnx ⟨x - 1, by omega, by omega⟩)])]
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_sub_cancel_right, zpow_add_one₀ hw]; ring
      have hsplit : ∑ j ∈ S, (((q : ℂ) ^ (2 * j - 1) - (q : ℂ) ^ (2 * N + 1)) * c (j - 1) +
            ((q : ℂ) ^ ((2 * N : ℤ) + 2 * j) - 1) * c j) * w ^ j =
          (∑ j ∈ S, (q : ℂ) ^ (2 * j - 1) * c (j - 1) * w ^ j) +
          (∑ j ∈ S, (q : ℂ) ^ ((2 * N : ℤ) + 2 * j) * c j * w ^ j) -
          (∑ j ∈ S, c j * w ^ j) -
          (∑ j ∈ S, (q : ℂ) ^ (2 * N + 1) * c (j - 1) * w ^ j) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit, ha1, ha2, hb1, hb2]
      linear_combination hsh
    have h0 := laurent_poly_coeff_zero hpoly (k + 1)
      (Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hq1_eq : (q : ℂ) ^ (2 * (k + 1) - 1) - (q : ℂ) ^ (2 * N + 1) =
        (q : ℂ) ^ (2 * k + 1) * (1 - (q : ℂ) ^ (2 * (N - k).toNat)) := by
      rw [mul_sub, mul_one, ← zpow_natCast (q : ℂ) (2 * (N - k).toNat), ← zpow_add₀ hqc]
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by ring
      have h2 : 2 * k + 1 + ((2 * (N - k).toNat : ℕ) : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, zpow_natCast]
    have hq2_eq : (q : ℂ) ^ ((2 * N : ℤ) + 2 * (k + 1)) =
        (q : ℂ) ^ (2 * (N + k + 1).toNat) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [add_sub_cancel_right, hq1_eq, hq2_eq] at h0
    linear_combination -h0
  rw [heval ζ hζ]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  simp only [Finset.mem_Icc] at hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (N : ℤ) - m := ⟨(N - k).toNat, by omega⟩
  subst hm
  induction m with
  | zero =>
    have hqN : qPoch q (2 * N) ≠ 0 := ne_of_gt (qPoch_pos hq0 hq1 (2 * N))
    have h2N : (N + (N : ℤ)).toNat = 2 * N := by omega
    have hN2 : ((N : ℤ) ^ 2).toNat = N ^ 2 := by
      exact_mod_cast Int.toNat_of_nonneg (sq_nonneg (N : ℤ))
    simp [htop, jtpCoeff, h2N, hN2, show qPoch q 0 = 1 from rfl, hqN]
  | succ m ihm =>
    by_cases hmN : (m + 1 : ℤ) ≤ 2 * N
    · have ih' := ihm (by omega)
      set j : ℤ := (N : ℤ) - (m + 1 : ℕ)
      have hj1 : j + 1 = (N : ℤ) - (m : ℕ) := by push_cast [j]; ring
      have hr1 := hrec j (by omega) (by omega)
      have hr2 := congr_arg (fun x : ℝ => (x : ℂ))
        (jtpCoeff_rec hq0 hq1 N j (by omega) (by omega))
      push_cast at hr2
      rw [hj1, ih'] at hr1
      rw [hj1] at hr2
      have hfactor : (q : ℂ) ^ (2 * j + 1) * (1 - (q : ℂ) ^ (2 * (N - j).toNat)) ≠ 0 := by
        apply mul_ne_zero (zpow_ne_zero _ hqc)
        exact_mod_cast ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
      exact mul_left_cancel₀ hfactor (hr1.symm.trans hr2)
    · exfalso; push_cast at hk; omega

private lemma jtp_tendsto (t : ℝ) (ht : 0 < t) (u : ℂ) {P : ℝ}
    (hP_pos : 0 < P)
    (hP : Tendsto (qPoch (Real.exp (-Real.pi * t))) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ =>
      (P : ℂ) * jtpFinProd (Real.exp (-Real.pi * t)) N
        (Complex.exp (2 * (Real.pi : ℂ) * I * u)))
      atTop (𝓝 (theta1D t u)) := by
  set q : ℝ := Real.exp (-Real.pi * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * u)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hPle : ∀ n : ℕ, P ≤ qPoch q n := fun n =>
    le_of_tendsto hP (eventually_atTop.mpr ⟨n, fun m hm => qPoch_antitone hq0 hq1 hm⟩)
  have hratio_le : ∀ (N : ℕ) (k : ℤ), |k| ≤ (N : ℤ) →
      0 ≤ qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat) ∧
      qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat) ≤ 1 / P := by
    intro N k hk
    have hpos1 := qPoch_pos hq0 hq1 (N - k).toNat
    have hpos2 := qPoch_pos hq0 hq1 (N + k).toNat
    refine ⟨div_nonneg (qPoch_pos hq0 hq1 _).le (mul_pos hpos1 hpos2).le, ?_⟩
    have hle1 : qPoch q (2 * N) ≤ qPoch q (N - k).toNat :=
      qPoch_antitone hq0 hq1 (by rw [abs_le] at hk; omega)
    have hle2 : P ≤ qPoch q (N + k).toNat := hPle _
    rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hP_pos]
    have : qPoch q (2 * N) * P ≤ qPoch q (N - k).toNat * qPoch q (N + k).toNat :=
      mul_le_mul hle1 hle2 hP_pos.le hpos1.le
    linarith
  have hterm_eq : ∀ k : ℤ, ((q : ℂ) ^ (k ^ 2).toNat) * ζ ^ k = thetaTerm t k u := by
    intro k
    have h1 : ((q : ℂ) ^ (k ^ 2).toNat) = Complex.exp (-(Real.pi * t * (k : ℝ) ^ 2 : ℝ)) := by
      have hr : q ^ (k ^ 2).toNat = Real.exp (-(Real.pi * t * (k : ℝ) ^ 2)) := by
        rw [show q = Real.exp (-Real.pi * t) from rfl, ← Real.exp_nat_mul]
        congr 1
        have : (((k ^ 2).toNat : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
          have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
          exact_mod_cast Int.toNat_of_nonneg hk2
        rw [this]; ring
      exact_mod_cast hr
    have h2 : ζ ^ k = Complex.exp (2 * (Real.pi : ℂ) * I * (k : ℂ) * u) := by
      rw [show ζ = Complex.exp (2 * (Real.pi : ℂ) * I * u) from rfl, ← Complex.exp_int_mul]
      congr 1; ring
    rw [h1, h2, ← Complex.exp_add, thetaTerm]
  have hF : ∀ N : ℕ, (P : ℂ) * jtpFinProd q N ζ =
      ∑' k : ℤ, (P : ℂ) * (jtpCoeff q N k : ℂ) * ζ ^ k := by
    intro N
    rw [jtp_finite hq0 hq1 N hζ, Finset.mul_sum,
      tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
    · exact Finset.sum_congr rfl fun k _ => by ring
    · intro k hk
      have : ¬ |k| ≤ (N : ℤ) := fun h => hk (Finset.mem_Icc.mpr (abs_le.mp h))
      simp [jtpCoeff, if_neg this]
  simp_rw [hF]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℤ => ‖thetaTerm t k u‖)
    (summable_thetaTerm t ht u).norm (fun k => ?_) ?_
  · have hcoef : Tendsto (fun N : ℕ =>
        P * (qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat)))
        atTop (𝓝 1) := by
      have h2N : Tendsto (fun N : ℕ => qPoch q (2 * N)) atTop (𝓝 P) :=
        hP.comp (tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun N hN => by omega⟩)
      have hNk1 : Tendsto (fun N : ℕ => qPoch q (N - k).toNat) atTop (𝓝 P) :=
        hP.comp (tendsto_atTop.mpr fun b => eventually_atTop.mpr
          ⟨b + k.natAbs, fun N hN => by omega⟩)
      have hNk2 : Tendsto (fun N : ℕ => qPoch q (N + k).toNat) atTop (𝓝 P) :=
        hP.comp (tendsto_atTop.mpr fun b => eventually_atTop.mpr
          ⟨b + k.natAbs, fun N hN => by omega⟩)
      have hlim : P * (P / (P * P)) = 1 := by field_simp [hP_pos.ne']
      rw [← hlim]
      exact tendsto_const_nhds.mul (h2N.div (hNk1.mul hNk2) (mul_pos hP_pos hP_pos).ne')
    have hev : (fun N : ℕ =>
        ((P * (qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat)) : ℝ) : ℂ) *
          thetaTerm t k u) =ᶠ[atTop]
        (fun N : ℕ => (P : ℂ) * (jtpCoeff q N k : ℂ) * ζ ^ k) := by
      refine eventually_atTop.mpr ⟨k.natAbs, fun N hN => ?_⟩
      have hk : |k| ≤ (N : ℤ) := by
        have : (k.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hN
        rw [Int.natCast_natAbs] at this; exact this
      simp only [jtpCoeff, if_pos hk, ← hterm_eq k]
      push_cast; ring
    refine Tendsto.congr' hev ?_
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hcoef).mul_const
      (thetaTerm t k u)
  · refine Eventually.of_forall fun N k => ?_
    by_cases hk : |k| ≤ (N : ℤ)
    · rcases hratio_le N k hk with ⟨hr0, hr1⟩
      have heq : (P : ℂ) * (jtpCoeff q N k : ℂ) * ζ ^ k =
          ((P * (qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat)) : ℝ) : ℂ) *
            thetaTerm t k u := by
        simp only [jtpCoeff, if_pos hk, ← hterm_eq k]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hP_pos.le hr0)]
      have hle1 : P * (qPoch q (2 * N) / (qPoch q (N - k).toNat * qPoch q (N + k).toNat)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hr1 hP_pos.le
        rwa [mul_one_div_cancel hP_pos.ne'] at this
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    · simp [jtpCoeff, if_neg hk]

private lemma tail_prod_norm_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {B : ℝ} (hB : 0 < B)
    {M : ℕ} (hM : q ^ (2 * M + 1) * B ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), M ≤ N → ∀ (ζ : ℂ), B⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ B →
      c ≤ ‖∏ m ∈ Finset.Ico M N,
        ((1 + (q : ℂ) ^ (2 * m + 1) * ζ) * (1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹))‖ := by
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  refine ⟨Real.exp (-4 * B / (1 - q ^ 2)), Real.exp_pos _, fun N _ ζ hζ1 hζ2 => ?_⟩
  have hinv : ‖ζ⁻¹‖ ≤ B := by
    rw [norm_inv]
    have hζpos : 0 < ‖ζ‖ := lt_of_lt_of_le (inv_pos.mpr hB) hζ1
    rw [inv_le_comm₀ hζpos hB]; exact hζ1
  have hfactor : ∀ (m : ℕ), M ≤ m → ∀ (w : ℂ), ‖w‖ ≤ B →
      Real.exp (-2 * B * q ^ (2 * m + 1)) ≤ ‖1 + (q : ℂ) ^ (2 * m + 1) * w‖ := by
    intro m hm w hw
    have hr : ‖(q : ℂ) ^ (2 * m + 1) * w‖ ≤ q ^ (2 * m + 1) * B := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    have hr12 : q ^ (2 * m + 1) * B ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hB.le) hM
    have h1 : 1 - q ^ (2 * m + 1) * B ≤ ‖1 + (q : ℂ) ^ (2 * m + 1) * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(q : ℂ) ^ (2 * m + 1) * w)
      simp only [norm_one, sub_neg_eq_add, neg_mul, norm_neg] at this
      linarith
    have h2 := one_sub_ge_exp_neg_two (mul_nonneg (pow_nonneg hq0.le _) hB.le) hr12
    exact le_trans ((congr_arg Real.exp (by ring)).trans_le h2) h1
  calc Real.exp (-4 * B / (1 - q ^ 2))
      ≤ Real.exp (∑ m ∈ Finset.Ico M N, (-4 * B * q ^ (2 * m + 1))) := by
        apply Real.exp_le_exp.mpr
        have hsum : ∑ m ∈ Finset.Ico M N, q ^ (2 * m + 1) ≤ 1 / (1 - q ^ 2) := by
          calc ∑ m ∈ Finset.Ico M N, q ^ (2 * m + 1)
              ≤ ∑ m ∈ Finset.Ico M N, (q ^ 2) ^ m := Finset.sum_le_sum fun m _ => by
                rw [← pow_mul]; exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
            _ ≤ ∑' m : ℕ, (q ^ 2) ^ m :=
                (summable_geometric_of_lt_one (sq_nonneg q) hq2).sum_le_tsum _
                  fun _ _ => by positivity
            _ = 1 / (1 - q ^ 2) := by
                rw [tsum_geometric_of_lt_one (sq_nonneg q) hq2, one_div]
        have heq : ∑ m ∈ Finset.Ico M N, (-4 * B * q ^ (2 * m + 1)) =
            -4 * B * ∑ m ∈ Finset.Ico M N, q ^ (2 * m + 1) := by rw [Finset.mul_sum]
        rw [heq, show -4 * B / (1 - q ^ 2) = -4 * B * (1 / (1 - q ^ 2)) by ring]
        have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * B by positivity)
        linarith
    _ = ∏ m ∈ Finset.Ico M N,
          (Real.exp (-2 * B * q ^ (2 * m + 1)) * Real.exp (-2 * B * q ^ (2 * m + 1))) := by
        rw [Real.exp_sum]; refine Finset.prod_congr rfl fun m _ => ?_
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ∏ m ∈ Finset.Ico M N,
          (‖1 + (q : ℂ) ^ (2 * m + 1) * ζ‖ * ‖1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹‖) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun m hm => ?_
        have hMm := (Finset.mem_Ico.mp hm).1
        exact mul_le_mul (hfactor m hMm ζ hζ2) (hfactor m hMm ζ⁻¹ hinv)
          (Real.exp_pos _).le (norm_nonneg _)
    _ = ‖∏ m ∈ Finset.Ico M N,
          ((1 + (q : ℂ) ^ (2 * m + 1) * ζ) * (1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹))‖ := by
        rw [norm_prod]; exact Finset.prod_congr rfl fun _ _ => (norm_mul _ _).symm

private lemma theta1D_eq_zero_iff (t : ℝ) (ht : 0 < t) (u : ℂ) :
    theta1D t u = 0 ↔
      ∃ m n : ℤ, u = ((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ)) := by
  set q : ℝ := Real.exp (-Real.pi * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * u)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨P, hP_pos, hP⟩ := exists_qPoch_tendsto hq0 hq1
  have hjtp := jtp_tendsto t ht u hP_pos hP
  have hzero_prod : theta1D t u = 0 ↔
      ∃ m : ℕ, 1 + (q : ℂ) ^ (2 * m + 1) * ζ = 0 ∨ 1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹ = 0 := by
    constructor
    · intro h0
      by_contra hno
      push Not at hno
      set B : ℝ := max ‖ζ‖ (max ‖ζ‖⁻¹ 1)
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
      have hζB : ‖ζ‖ ≤ B := le_max_left _ _
      have hBζ : B⁻¹ ≤ ‖ζ‖ := by
        have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
        rw [inv_le_comm₀ hB hpos]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      obtain ⟨M, hM⟩ : ∃ M : ℕ, q ^ (2 * M + 1) * B ≤ 1 / 2 := by
        have ht' : Tendsto (fun m : ℕ => q ^ (2 * m + 1) * B) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
            (tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => by omega⟩)).mul_const B
        exact ((tendsto_order.mp ht').2 (1 / 2) (by norm_num)).exists.imp fun _ h => h.le
      obtain ⟨c, hc_pos, htail⟩ := tail_prod_norm_lower hq0 hq1 hB hM
      set head : ℂ := jtpFinProd q M ζ
      have hhead : 0 < ‖head‖ := norm_pos_iff.mpr
        (Finset.prod_ne_zero_iff.mpr fun m _ => mul_ne_zero (hno m).1 (hno m).2)
      have hlow : ∀ᶠ N : ℕ in atTop,
          P * ‖head‖ * c ≤ ‖(P : ℂ) * jtpFinProd q N ζ‖ := by
        refine eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
        have hsp : jtpFinProd q N ζ = head * ∏ m ∈ Finset.Ico M N,
            ((1 + (q : ℂ) ^ (2 * m + 1) * ζ) * (1 + (q : ℂ) ^ (2 * m + 1) * ζ⁻¹)) :=
          (Finset.prod_range_mul_prod_Ico _ hN).symm
        rw [hsp, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (htail N hN ζ hBζ hζB) hhead.le) hP_pos.le
      have hlim : P * ‖head‖ * c ≤ ‖theta1D t u‖ := ge_of_tendsto hjtp.norm hlow
      rw [h0, norm_zero] at hlim
      linarith [mul_pos (mul_pos hP_pos hhead) hc_pos]
    · rintro ⟨m, hm⟩
      have hev : (fun _ : ℕ => (0 : ℂ)) =ᶠ[atTop] (fun N : ℕ => (P : ℂ) * jtpFinProd q N ζ) := by
        refine eventually_atTop.mpr ⟨m + 1, fun N hN => ?_⟩
        have hfac : jtpFinProd q N ζ = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hN) (mul_eq_zero.mpr hm)
        simp [hfac]
      exact tendsto_nhds_unique hjtp (tendsto_const_nhds.congr' hev)
  rw [hzero_prod]
  constructor
  · rintro ⟨m, hm | hm⟩
    · have hexp : Complex.exp (2 * (Real.pi : ℂ) * I *
          (u - (1 / 2 + ((-(m : ℤ) - 1 : ℤ) + 1 / 2) * (I * (t : ℂ))))) = 1 := by
        have h1 : (q : ℂ) ^ (2 * m + 1) * ζ = -1 := by linear_combination hm
        have h2 : (q : ℂ) ^ (2 * m + 1) =
            Complex.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi * t : ℝ)) := by
          have : q ^ (2 * m + 1) = Real.exp (-((2 * m + 1 : ℕ) * Real.pi * t)) := by
            rw [show q = Real.exp (-Real.pi * t) from rfl, ← Real.exp_nat_mul]; congr 1; ring
          exact_mod_cast this
        rw [h2, show ζ = Complex.exp (2 * (Real.pi : ℂ) * I * u) from rfl,
          ← Complex.exp_add] at h1
        have h3 : 2 * (Real.pi : ℂ) * I *
            (u - (1 / 2 + ((-(m : ℤ) - 1 : ℤ) + 1 / 2) * (I * (t : ℂ)))) =
            (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi * t : ℝ) + 2 * (Real.pi : ℂ) * I * u) -
              (Real.pi : ℂ) * I := by
          push_cast; ring_nf; simp only [I_sq]; ring
        rw [h3, Complex.exp_sub, h1, Complex.exp_pi_mul_I]; norm_num
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      refine ⟨k, -(m : ℤ) - 1, ?_⟩
      have hpi : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
      have hsub : u - (1 / 2 + ((-(m : ℤ) - 1 : ℤ) + 1 / 2) * (I * (t : ℂ))) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi; rw [hk]; ring
      linear_combination hsub
    · have hexp : Complex.exp (2 * (Real.pi : ℂ) * I *
          (u - (1 / 2 + ((m : ℂ) + 1 / 2) * (I * (t : ℂ))))) = 1 := by
        have h1 : (q : ℂ) ^ (2 * m + 1) = -ζ := by
          have := congr_arg (· * ζ) hm
          simp only [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hζ, mul_one, zero_mul] at this
          linear_combination this
        have h2 : (q : ℂ) ^ (2 * m + 1) =
            Complex.exp (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi * t : ℝ)) := by
          have : q ^ (2 * m + 1) = Real.exp (-((2 * m + 1 : ℕ) * Real.pi * t)) := by
            rw [show q = Real.exp (-Real.pi * t) from rfl, ← Real.exp_nat_mul]; congr 1; ring
          exact_mod_cast this
        rw [h2] at h1
        have h3 : 2 * (Real.pi : ℂ) * I *
            (u - (1 / 2 + ((m : ℂ) + 1 / 2) * (I * (t : ℂ)))) =
            (2 * (Real.pi : ℂ) * I * u -
              (-(((2 * m + 1 : ℕ) : ℝ) * Real.pi * t : ℝ))) - (Real.pi : ℂ) * I := by
          push_cast; ring_nf; simp only [I_sq]; ring
        rw [h3, Complex.exp_sub, Complex.exp_sub,
          show Complex.exp (2 * (Real.pi : ℂ) * I * u) = ζ from rfl, h1, Complex.exp_pi_mul_I]
        field_simp [hζ]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      refine ⟨k, (m : ℤ), ?_⟩
      have hpi : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
      have hsub : u - (1 / 2 + ((m : ℂ) + 1 / 2) * (I * (t : ℂ))) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi; rw [hk]; ring
      push_cast; linear_combination hsub
  · rintro ⟨m, n, rfl⟩
    by_cases hn : 0 ≤ n
    · refine ⟨n.toNat, Or.inr ?_⟩
      have h1 : (q : ℂ) ^ (2 * n.toNat + 1) * ζ⁻¹ = -1 := by
        have h2 : (q : ℂ) ^ (2 * n.toNat + 1) =
            Complex.exp (-(((2 * n.toNat + 1 : ℕ) : ℝ) * Real.pi * t : ℝ)) := by
          have : q ^ (2 * n.toNat + 1) = Real.exp (-((2 * n.toNat + 1 : ℕ) * Real.pi * t)) := by
            rw [show q = Real.exp (-Real.pi * t) from rfl, ← Real.exp_nat_mul]; congr 1; ring
          exact_mod_cast this
        rw [h2, show ζ = Complex.exp _ from rfl, ← Complex.exp_neg, ← Complex.exp_add]
        have hn' : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hn
        have hexp : (-(((2 * n.toNat + 1 : ℕ) : ℝ) * Real.pi * t : ℝ) : ℂ) +
            -(2 * (Real.pi : ℂ) * I * (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ)))) =
            -(Real.pi : ℂ) * I + ((-(m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          push_cast; rw [hn']; ring_nf; simp only [I_sq]; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have : -(Real.pi : ℂ) * I = -((Real.pi : ℂ) * I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [h1]; ring
    · push Not at hn
      set r : ℕ := (-n - 1).toNat
      refine ⟨r, Or.inl ?_⟩
      have hr : (r : ℂ) = -(n : ℂ) - 1 := by
        have : ((r : ℕ) : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have h1 : (q : ℂ) ^ (2 * r + 1) * ζ = -1 := by
        have h2 : (q : ℂ) ^ (2 * r + 1) =
            Complex.exp (-(((2 * r + 1 : ℕ) : ℝ) * Real.pi * t : ℝ)) := by
          have : q ^ (2 * r + 1) = Real.exp (-((2 * r + 1 : ℕ) * Real.pi * t)) := by
            rw [show q = Real.exp (-Real.pi * t) from rfl, ← Real.exp_nat_mul]; congr 1; ring
          exact_mod_cast this
        rw [h2, show ζ = Complex.exp _ from rfl, ← Complex.exp_add]
        have hexp : (-(((2 * r + 1 : ℕ) : ℝ) * Real.pi * t : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * I * (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ))) =
            (Real.pi : ℂ) * I + (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          push_cast; rw [hr]; ring_nf; simp only [I_sq]; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_pi_mul_I]
      rw [h1]; ring

private lemma deriv_theta1D_zero_ne_zero (t : ℝ) (ht : 0 < t) :
    deriv (theta1D t) ((1 : ℂ) / 2 + (1 / 2) * (I * (t : ℂ))) ≠ 0 := by
  set u0 : ℂ := (1 : ℂ) / 2 + (1 / 2) * (I * (t : ℂ))
  set q : ℝ := Real.exp (-Real.pi * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨P, hP_pos, hP⟩ := exists_qPoch_tendsto hq0 hq1
  set B : ℝ := q⁻¹
  have hB : 0 < B := inv_pos.mpr hq0
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, q ^ (2 * M0 + 1) * B ≤ 1 / 2 := by
    have ht' : Tendsto (fun m : ℕ => q ^ (2 * m + 1) * B) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
        (tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => by omega⟩)).mul_const B
    exact ((tendsto_order.mp ht').2 (1 / 2) (by norm_num)).exists.imp fun _ h => h.le
  set M : ℕ := max M0 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMB : q ^ (2 * M + 1) * B ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hB.le) hM0
  obtain ⟨c, hc_pos, htail⟩ := tail_prod_norm_lower hq0 hq1 hB hMB
  set ζf : ℝ → ℂ := fun δ => Complex.exp (2 * (Real.pi : ℂ) * I * (u0 + (δ : ℂ)))
  have hζ0 : ζf 0 = -(q : ℂ) := by
    simp only [ζf, Complex.ofReal_zero, add_zero, u0]
    have : 2 * (Real.pi : ℂ) * I * ((1 : ℂ) / 2 + (1 / 2) * (I * (t : ℂ))) =
        (Real.pi : ℂ) * I + (-(Real.pi * t) : ℝ) := by
      push_cast; ring_nf; simp only [I_sq]; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    dsimp only [q]; rw [show -Real.pi * t = -(Real.pi * t) by ring]; ring
  have hζ_eq : ∀ δ : ℝ, ζf δ = -(q : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * (δ : ℂ)) := by
    intro δ; dsimp only [ζf]; rw [mul_add, Complex.exp_add, ← hζ0]; simp [ζf]
  have hζ_norm : ∀ δ : ℝ, ‖ζf δ‖ = q := by
    intro δ
    rw [hζ_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have : 2 * (Real.pi : ℂ) * I * (δ : ℂ) = ((2 * Real.pi * δ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  set headG : ℝ → ℂ := fun δ => (1 + (q : ℂ) * ζf δ) *
    ∏ m ∈ Finset.Ico 1 M,
      ((1 + (q : ℂ) ^ (2 * m + 1) * ζf δ) * (1 + (q : ℂ) ^ (2 * m + 1) * (ζf δ)⁻¹))
  have hheadG0 : 0 < ‖headG 0‖ := by
    apply norm_pos_iff.mpr
    simp only [headG, hζ0]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m hm => mul_ne_zero ?_ ?_)
    · have : (1 : ℂ) + (q : ℂ) * -(q : ℂ) = ((1 - q ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by norm_num)))
    · have : (1 : ℂ) + (q : ℂ) ^ (2 * m + 1) * -(q : ℂ) = ((1 - q ^ (2 * m + 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]; exact_mod_cast ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
    · have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have : (1 : ℂ) + (q : ℂ) ^ (2 * m + 1) * (-(q : ℂ))⁻¹ =
          ((1 - q ^ (2 * m) : ℝ) : ℂ) := by
        have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
        have hp : (q : ℂ) ^ (2 * m + 1) = (q : ℂ) ^ (2 * m) * (q : ℂ) := by ring
        rw [hp]; field_simp [hqc]; push_cast; ring
      rw [this]; exact_mod_cast ne_of_gt (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
  have hheadG_cont : ContinuousAt headG 0 := by
    have hζc : Continuous ζf := by unfold ζf; fun_prop
    refine ContinuousAt.mul (by fun_prop) (tendsto_finsetProd _ fun m _ =>
      ContinuousAt.mul (by fun_prop) (ContinuousAt.add continuousAt_const
        (ContinuousAt.mul continuousAt_const (hζc.continuousAt.inv₀
          (by rw [hζ0]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hq0.ne'))))))
  have hlow_theta : ∀ δ : ℝ,
      P * ‖headG δ‖ * c * ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ))‖ ≤
        ‖theta1D t (u0 + (δ : ℂ))‖ := by
    intro δ
    have hfactor1 : 1 + (q : ℂ) * (ζf δ)⁻¹ =
        1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ)) := by
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      rw [hζ_eq, mul_inv, ← Complex.exp_neg]
      have : -(2 * (Real.pi : ℂ) * I * (δ : ℂ)) = -2 * (Real.pi : ℂ) * I * (δ : ℂ) := by ring
      rw [this]; field_simp [hqc]; ring
    have hev : ∀ᶠ N : ℕ in atTop,
        P * ‖headG δ‖ * c * ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ))‖ ≤
          ‖(P : ℂ) * jtpFinProd q N (ζf δ)‖ := by
      refine eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
      have hsp : jtpFinProd q N (ζf δ) =
          (1 + (q : ℂ) * (ζf δ)⁻¹) * headG δ *
            ∏ m ∈ Finset.Ico M N,
              ((1 + (q : ℂ) ^ (2 * m + 1) * ζf δ) *
               (1 + (q : ℂ) ^ (2 * m + 1) * (ζf δ)⁻¹)) := by
        unfold jtpFinProd
        rw [← Finset.prod_range_mul_prod_Ico _ hN, ← Finset.prod_range_mul_prod_Ico _ hM1]
        simp only [Finset.prod_range_one]; dsimp only [headG]; ring
      have hPsp : ‖(P : ℂ) * jtpFinProd q N (ζf δ)‖ =
          P * (‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ))‖ * ‖headG δ‖ *
            ‖∏ m ∈ Finset.Ico M N,
              ((1 + (q : ℂ) ^ (2 * m + 1) * ζf δ) *
               (1 + (q : ℂ) ^ (2 * m + 1) * (ζf δ)⁻¹))‖) := by
        rw [hsp, hfactor1, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hP_pos.le]
      rw [hPsp]
      have hB1 : B⁻¹ ≤ ‖ζf δ‖ := by simp [B, hζ_norm]
      have hB2 : ‖ζf δ‖ ≤ B := by
        rw [hζ_norm]; exact le_trans hq1.le ((one_le_inv₀ hq0).mpr hq1.le)
      have htN := htail N hN (ζf δ) hB1 hB2
      have hlhs_eq : P * ‖headG δ‖ * c * ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ))‖ =
          P * (‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * (δ : ℂ))‖ * ‖headG δ‖ * c) := by ring
      exact hlhs_eq.trans_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htN (by positivity)) hP_pos.le)
    exact ge_of_tendsto (jtp_tendsto t ht (u0 + (δ : ℂ)) hP_pos hP).norm hev
  intro hderiv0
  have hu0_zero : theta1D t u0 = 0 :=
    (theta1D_eq_zero_iff t ht u0).mpr ⟨0, 0, by simp [u0]⟩
  have hhd : HasDerivAt (theta1D t) 0 u0 := by
    rw [← hderiv0]; exact (differentiable_theta1D t ht u0).hasDerivAt
  have hslope1 : Tendsto (fun n : ℕ =>
      ‖theta1D t (u0 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))‖ / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n =>
        Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))⟩
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).trans (by simp)
    have hs := ((hasDerivAt_iff_tendsto_slope_zero.mp hhd).comp hseq).norm
    rw [norm_zero] at hs
    refine hs.congr fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [Function.comp_apply]
    rw [hu0_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, mul_comm, ← div_eq_mul_inv]
  have hhd_exp : HasDerivAt (fun w : ℂ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * I * w))
      (2 * (Real.pi : ℂ) * I) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => -2 * (Real.pi : ℂ) * I * w)
        (-2 * (Real.pi : ℂ) * I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-2 * (Real.pi : ℂ) * I)
    simpa using h1.cexp.const_sub (1 : ℂ)
  have hslope2 : Tendsto (fun n : ℕ =>
      P * ‖headG (1 / ((n : ℝ) + 1))‖ * c *
        (‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))‖ /
          (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (P * ‖headG 0‖ * c * (2 * Real.pi))) := by
    have hd_seq : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc_seq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(Complex.continuous_ofReal.continuousAt.tendsto.comp hd_seq).trans (by simp),
        Eventually.of_forall fun n =>
          Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))⟩
    have hs := ((hasDerivAt_iff_tendsto_slope_zero.mp hhd_exp).comp hc_seq).norm
    have hnorm_lim : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    have hs' : Tendsto (fun n : ℕ =>
        ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))‖ /
          (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * Real.pi)) := by
      rw [← hnorm_lim]
      refine hs.congr fun n => ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [Function.comp_apply]
      rw [mul_zero, Complex.exp_zero, sub_self, sub_zero, zero_add, smul_eq_mul, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm, ← div_eq_mul_inv]
    exact (((hheadG_cont.norm.tendsto.comp hd_seq).const_mul P).mul_const c).mul hs'
  have hle : P * ‖headG 0‖ * c * (2 * Real.pi) ≤ 0 :=
    le_of_tendsto_of_tendsto hslope2 hslope1 (Eventually.of_forall fun n => by
      dsimp only
      have hdpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hlow_theta _) hdpos.le)
  linarith [mul_pos (mul_pos (mul_pos hP_pos hheadG0) hc_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]

private lemma theta1D_add_period (t : ℝ) (_ht : 0 < t) (u : ℂ) :
    theta1D t (u + I * (t : ℂ)) =
      Complex.exp ((Real.pi * t : ℝ) - 2 * (Real.pi : ℂ) * I * u) * theta1D t u := by
  unfold theta1D
  rw [← tsum_mul_left, ← Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))]
  congr 1; ext k
  have hk : Equiv.addRight (-1 : ℤ) k = k - 1 := rfl
  simp only [hk, thetaTerm, ← Complex.exp_add]
  congr 1; push_cast; ring_nf; simp only [I_sq]; ring

private lemma deriv_theta1D_at_any_zero (t : ℝ) (ht : 0 < t) (m n : ℤ) :
    deriv (theta1D t) (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ))) ≠ 0 := by
  have hshift1 : ∀ u : ℂ, deriv (theta1D t) (u + 1) = deriv (theta1D t) u := fun u => by
    have : deriv (fun w => theta1D t (w + 1)) u = deriv (theta1D t) (u + 1) := by
      exact ((differentiable_theta1D t ht (u + 1)).hasDerivAt.comp_add_const u 1).deriv
    rw [← this, show (fun w => theta1D t (w + 1)) = theta1D t from funext (theta1D_add_one t)]
  have hshiftT : ∀ u : ℂ, theta1D t u = 0 →
      (deriv (theta1D t) (u + I * (t : ℂ)) ≠ 0 ↔ deriv (theta1D t) u ≠ 0) := fun u hu0 => by
    set g : ℂ → ℂ := fun w => Complex.exp ((Real.pi * t : ℝ) - 2 * (Real.pi : ℂ) * I * w)
    have hgd : DifferentiableAt ℂ g u := by unfold g; fun_prop
    have hmul : HasDerivAt (fun w => g w * theta1D t w)
        (deriv g u * theta1D t u + g u * deriv (theta1D t) u) u :=
      hgd.hasDerivAt.mul (differentiable_theta1D t ht u).hasDerivAt
    have hcomp : HasDerivAt (fun w => theta1D t (w + I * (t : ℂ)))
        (deriv (theta1D t) (u + I * (t : ℂ))) u := by
      exact (differentiable_theta1D t ht (u + I * (t : ℂ))).hasDerivAt.comp_add_const u _
    have heq : deriv (theta1D t) (u + I * (t : ℂ)) = g u * deriv (theta1D t) u := by
      have h := hcomp.unique (hmul.congr_of_eventuallyEq
        (Eventually.of_forall fun w => theta1D_add_period t ht w))
      rw [hu0, mul_zero, zero_add] at h; exact h
    rw [heq]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (Complex.exp_ne_zero _) h⟩
  have hm_ind : ∀ (k : ℤ) (v : ℂ), deriv (theta1D t) (v + (k : ℂ)) = deriv (theta1D t) v := by
    intro k
    induction k using Int.induction_on with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      have : v + ((((k : ℕ) : ℤ) + 1 : ℤ) : ℂ) = (v + (((k : ℕ) : ℤ) : ℂ)) + 1 := by
        push_cast; ring
      rw [this, hshift1, ih]
    | pred k ih =>
      intro v
      have : (v + (((-(k : ℤ) - 1 : ℤ)) : ℂ)) + 1 = v + ((-(k : ℤ) : ℤ) : ℂ) := by
        push_cast; ring
      rw [← hshift1, this, ih]
  have hrw : ((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ)) =
      (1 / 2 + ((n : ℂ) + 1 / 2) * (I * (t : ℂ))) + (m : ℂ) := by ring
  rw [hrw, hm_ind]
  clear hrw
  induction n using Int.induction_on with
  | zero => simpa using deriv_theta1D_zero_ne_zero t ht
  | succ k ih =>
    have h1 : (1 : ℂ) / 2 + (((((k : ℕ) : ℤ) + 1 : ℤ) : ℂ) + 1 / 2) * (I * (t : ℂ)) =
        ((1 : ℂ) / 2 + ((((k : ℕ) : ℤ) : ℂ) + 1 / 2) * (I * (t : ℂ))) + I * (t : ℂ) := by
      push_cast; ring
    rw [h1]
    exact (hshiftT _ ((theta1D_eq_zero_iff t ht _).mpr ⟨0, (k : ℤ), by simp⟩)).mpr ih
  | pred k ih =>
    have h1 : (1 : ℂ) / 2 + (((-((k : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) * (I * (t : ℂ)) =
        ((1 : ℂ) / 2 + (((-((k : ℕ) : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) * (I * (t : ℂ))) +
          I * (t : ℂ) := by push_cast; ring
    rw [h1] at ih
    exact (hshiftT _ ((theta1D_eq_zero_iff t ht _).mpr
      ⟨0, -(k : ℤ) - 1, by push_cast; ring⟩)).mp ih

/-! ### Section 3: Auxiliary 1D pair `(f0, f1)`, 2D Riemann theta on `A_{Ω₀}`, and `(s₁, s₂)` -/

private noncomputable def f0 (t : ℝ) (u : ℂ) : ℂ := theta1D t u

private noncomputable def f1 (t : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * t / 4 : ℝ) + (Real.pi : ℂ) * I * u) *
    theta1D t (u + I * (t : ℂ) / 2)

private lemma differentiable_f0 (t : ℝ) (ht : 0 < t) : Differentiable ℂ (f0 t) :=
  differentiable_theta1D t ht

private lemma differentiable_f1 (t : ℝ) (ht : 0 < t) : Differentiable ℂ (f1 t) := by
  intro u
  unfold f1
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact (differentiable_theta1D t ht _).comp u (by fun_prop)

private lemma f0_add_one (t : ℝ) (u : ℂ) : f0 t (u + 1) = f0 t u :=
  theta1D_add_one t u

private lemma f1_add_one (t : ℝ) (u : ℂ) : f1 t (u + 1) = -f1 t u := by
  unfold f1
  have h1 : u + 1 + I * (t : ℂ) / 2 = (u + I * (t : ℂ) / 2) + 1 := by ring
  have h2 : (-(Real.pi * t / 4 : ℝ) : ℂ) + (Real.pi : ℂ) * I * (u + 1) =
      (-(Real.pi * t / 4 : ℝ) + (Real.pi : ℂ) * I * u) + (Real.pi : ℂ) * I := by ring
  rw [h1, theta1D_add_one, h2, Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma f0_neg (t : ℝ) (u : ℂ) : f0 t (-u) = f0 t u := theta1D_neg t u

private lemma f1_neg (t : ℝ) (ht : 0 < t) (u : ℂ) : f1 t (-u) = f1 t u := by
  unfold f1
  have h1 : -u + I * (t : ℂ) / 2 = -(u + I * (t : ℂ) / 2) + I * (t : ℂ) := by ring
  rw [h1, theta1D_add_period t ht, theta1D_neg, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring_nf; simp only [I_sq]; ring

private lemma f0_add_half (t : ℝ) (u : ℂ) :
    f0 t (u + I * (t : ℂ) / 2) =
      Complex.exp ((Real.pi * t / 4 : ℝ) - (Real.pi : ℂ) * I * u) * f1 t u := by
  unfold f0 f1
  rw [← mul_assoc, ← Complex.exp_add]
  have : ((Real.pi * t / 4 : ℝ) : ℂ) - (Real.pi : ℂ) * I * u +
      (-(Real.pi * t / 4 : ℝ) + (Real.pi : ℂ) * I * u) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_mul]

private lemma f1_add_half (t : ℝ) (ht : 0 < t) (u : ℂ) :
    f1 t (u + I * (t : ℂ) / 2) =
      Complex.exp ((Real.pi * t / 4 : ℝ) - (Real.pi : ℂ) * I * u) * f0 t u := by
  unfold f1 f0
  have h1 : u + I * (t : ℂ) / 2 + I * (t : ℂ) / 2 = u + I * (t : ℂ) := by ring
  rw [h1, theta1D_add_period t ht, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring_nf; simp only [I_sq]; ring

private lemma f0_eq_zero_iff (t : ℝ) (ht : 0 < t) (u : ℂ) :
    f0 t u = 0 ↔ ∃ m n : ℤ, u = ((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ)) :=
  theta1D_eq_zero_iff t ht u

private lemma f1_eq_zero_iff (t : ℝ) (ht : 0 < t) (u : ℂ) :
    f1 t u = 0 ↔ ∃ m n : ℤ, u = ((m : ℂ) + 1 / 2) + (n : ℂ) * (I * (t : ℂ)) := by
  unfold f1
  rw [mul_eq_zero_iff_left (Complex.exp_ne_zero _), theta1D_eq_zero_iff t ht]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by linear_combination h⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩

private lemma not_f0_and_f1_zero (t : ℝ) (ht : 0 < t) (u : ℂ) :
    ¬ (f0 t u = 0 ∧ f1 t u = 0) := by
  rintro ⟨h0, h1⟩
  rw [f0_eq_zero_iff t ht] at h0
  rw [f1_eq_zero_iff t ht] at h1
  rcases h0 with ⟨m1, n1, hu1⟩
  rcases h1 with ⟨m2, n2, hu2⟩
  have him := congr_arg Complex.im (hu1.symm.trans hu2)
  have him1 : (((m1 : ℂ) + 1 / 2) + ((n1 : ℂ) + 1 / 2) * (I * (t : ℂ))).im =
      ((n1 : ℝ) + 1 / 2) * t := by simp [add_mul]
  have him2 : (((m2 : ℂ) + 1 / 2) + (n2 : ℂ) * (I * (t : ℂ))).im = (n2 : ℝ) * t := by simp
  rw [him1, him2] at him
  have h1 : (n1 : ℝ) + 1 / 2 = (n2 : ℝ) := mul_right_cancel₀ ht.ne' him
  have h2 : 2 * n1 + 1 = 2 * n2 := by exact_mod_cast (show 2 * (n1 : ℝ) + 1 = 2 * (n2 : ℝ) by linarith)
  omega

private lemma deriv_f1_at_zero_ne_zero (t : ℝ) (ht : 0 < t) (m n : ℤ) :
    deriv (f1 t) (((m : ℂ) + 1 / 2) + (n : ℂ) * (I * (t : ℂ))) ≠ 0 := by
  set u : ℂ := ((m : ℂ) + 1 / 2) + (n : ℂ) * (I * (t : ℂ))
  set g : ℂ → ℂ := fun w => Complex.exp (-(Real.pi * t / 4 : ℝ) + (Real.pi : ℂ) * I * w)
  have hgd : DifferentiableAt ℂ g u := by unfold g; fun_prop
  have hth0 : theta1D t (u + I * (t : ℂ) / 2) = 0 :=
    (theta1D_eq_zero_iff t ht _).mpr ⟨m, n, by simp only [u]; ring⟩
  have hthd : HasDerivAt (fun w => theta1D t (w + I * (t : ℂ) / 2))
      (deriv (theta1D t) (u + I * (t : ℂ) / 2)) u :=
    (differentiable_theta1D t ht _).hasDerivAt.comp_add_const u _
  have hprod := (hgd.hasDerivAt.mul hthd).deriv
  change deriv (f1 t) u = _ at hprod
  rw [hprod, hth0, mul_zero, zero_add]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  have hrw : u + I * (t : ℂ) / 2 = ((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * (I * (t : ℂ)) := by
    simp only [u]; ring
  rw [hrw]
  exact deriv_theta1D_at_any_zero t ht m n

private noncomputable def tPlus : ℝ := 2 * Real.sqrt 3
private noncomputable def tMinus : ℝ := 2 / Real.sqrt 3

private lemma tPlus_pos : 0 < tPlus := mul_pos (by norm_num) sqrt3_pos
private lemma tMinus_pos : 0 < tMinus := div_pos (by norm_num) sqrt3_pos

private noncomputable def theta2 (z : Fin 2 → ℂ) : ℂ :=
  f0 tPlus (z 0 + z 1) * f0 tMinus (z 0 - z 1) +
    f1 tPlus (z 0 + z 1) * f1 tMinus (z 0 - z 1)

private lemma differentiable_theta2 : Differentiable ℂ theta2 := by
  intro z
  unfold theta2
  have h0 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 0) z := differentiableAt_pi.mp differentiableAt_id 0
  have h1 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 1) z := differentiableAt_pi.mp differentiableAt_id 1
  exact (((differentiable_f0 tPlus tPlus_pos _).comp z (h0.add h1)).mul
    ((differentiable_f0 tMinus tMinus_pos _).comp z (h0.sub h1))).add
    (((differentiable_f1 tPlus tPlus_pos _).comp z (h0.add h1)).mul
    ((differentiable_f1 tMinus tMinus_pos _).comp z (h0.sub h1)))

private lemma theta2_neg (z : Fin 2 → ℂ) : theta2 (-z) = theta2 z := by
  simp only [theta2, Pi.neg_apply, show -z 0 + -z 1 = -(z 0 + z 1) by ring,
    show -z 0 - -z 1 = -(z 0 - z 1) by ring, f0_neg, f1_neg tPlus tPlus_pos,
    f1_neg tMinus tMinus_pos]

private lemma thetaFactor_zero (Ω : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    thetaFactor Ω 0 z = 1 := by
  simp [thetaFactor, dotProduct]

private lemma thetaFactor_ne_zero (Ω : Matrix (Fin 2) (Fin 2) ℂ) (n : Fin 2 → ℤ)
    (z : Fin 2 → ℂ) : thetaFactor Ω n z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma thetaFactor_cocycle {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω.IsSymm)
    (m₁ n₁ _m₂ n₂ : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    thetaFactor Ω (n₁ + n₂) z =
      thetaFactor Ω n₂ (z + periodVec Ω m₁ n₁) * thetaFactor Ω n₁ z := by
  have hsym : Ω 1 0 = Ω 0 1 := by
    have := congr_arg (fun M => M 0 1) hΩ; simpa [Matrix.transpose_apply] using this
  unfold thetaFactor periodVec
  rw [← Complex.exp_add]
  set k : ℤ := -(n₂ 0 * m₁ 0 + n₂ 1 * m₁ 1)
  have hexp :
      (-(Real.pi : ℂ) * I *
          dotProduct (fun i => ((n₂ + n₁) i : ℂ)) (Ω.mulVec (fun i => ((n₂ + n₁) i : ℂ))) -
        2 * (Real.pi : ℂ) * I * dotProduct (fun i => ((n₂ + n₁) i : ℂ)) z) +
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) =
      (-(Real.pi : ℂ) * I *
          dotProduct (fun i => (n₂ i : ℂ)) (Ω.mulVec (fun i => (n₂ i : ℂ))) -
        2 * (Real.pi : ℂ) * I *
          dotProduct (fun i => (n₂ i : ℂ))
            (z + ((fun i => (m₁ i : ℂ)) + Ω.mulVec (fun i => (n₁ i : ℂ))))) +
      (-(Real.pi : ℂ) * I *
          dotProduct (fun i => (n₁ i : ℂ)) (Ω.mulVec (fun i => (n₁ i : ℂ))) -
        2 * (Real.pi : ℂ) * I * dotProduct (fun i => (n₁ i : ℂ)) z) := by
    simp only [k, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply, hsym]
    push_cast; ring
  rw [add_comm n₁ n₂, ← hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma thetaFactor_differentiable (Ω : Matrix (Fin 2) (Fin 2) ℂ) (n : Fin 2 → ℤ) :
    Differentiable ℂ (thetaFactor Ω n) := by
  intro z
  unfold thetaFactor
  simp only [dotProduct, Fin.sum_univ_two]
  have h0 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 0) z :=
    differentiableAt_pi.mp differentiableAt_id 0
  have h1 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  exact (DifferentiableAt.sub (differentiableAt_const _)
    (DifferentiableAt.mul (differentiableAt_const _)
      ((h0.const_mul _).add (h1.const_mul _)))).cexp

private lemma omega0_apply (i j : Fin 2) :
    omega0 i j = (if i = j then (2 : ℂ) else 1) * I / (Real.sqrt 3 : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [omega0]

private lemma periodVec_zero : periodVec omega0 0 0 = 0 := by
  ext i; fin_cases i <;> simp [periodVec, Matrix.mulVec_eq_sum]

private lemma periodVec_add (m₁ n₁ m₂ n₂ : Fin 2 → ℤ) :
    periodVec omega0 (m₁ + m₂) (n₁ + n₂) =
      periodVec omega0 m₁ n₁ + periodVec omega0 m₂ n₂ := by
  have hn : (fun j => ((n₁ + n₂) j : ℂ)) = (fun j => (n₁ j : ℂ)) + (fun j => (n₂ j : ℂ)) := by
    ext j; simp
  ext i; dsimp only [periodVec]; rw [hn, Matrix.mulVec_add]
  simp only [Pi.add_apply, Int.cast_add]; ring

private lemma periodVec_neg (m n : Fin 2 → ℤ) :
    periodVec omega0 (-m) (-n) = -periodVec omega0 m n := by
  have hn : (fun j => ((-n) j : ℂ)) = -(fun j => (n j : ℂ)) := by ext j; simp
  ext i; dsimp only [periodVec]; rw [hn, Matrix.mulVec_neg]
  simp only [Pi.neg_apply, Pi.add_apply, Int.cast_neg]; ring

private lemma periodVec_eval (m n : Fin 2 → ℤ) :
    periodVec omega0 m n 0 = (m 0 : ℂ) + (2 * (n 0 : ℂ) + (n 1 : ℂ)) * I / (Real.sqrt 3 : ℂ) ∧
    periodVec omega0 m n 1 = (m 1 : ℂ) + ((n 0 : ℂ) + 2 * (n 1 : ℂ)) * I / (Real.sqrt 3 : ℂ) := by
  simp only [periodVec, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    omega0_apply, ↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero]
  constructor <;> ring

private lemma theta2_period (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    theta2 (z + periodVec omega0 m n) = thetaFactor omega0 n z * theta2 z := by
  have he1 : ∀ w : Fin 2 → ℂ, theta2 (w + ![1, 0]) = theta2 w := fun w => by
    simp only [theta2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show w 0 + 1 + (w 1 + 0) = (w 0 + w 1) + 1 by ring,
      show w 0 + 1 - (w 1 + 0) = (w 0 - w 1) + 1 by ring, f0_add_one, f1_add_one]
    ring
  have he2 : ∀ w : Fin 2 → ℂ, theta2 (w + ![0, 1]) = theta2 w := fun w => by
    have hsub : ∀ u : ℂ, f0 tMinus (u - 1) = f0 tMinus u := fun u => by
      have := f0_add_one tMinus (u - 1); rw [sub_add_cancel] at this; exact this.symm
    have hsub1 : ∀ u : ℂ, f1 tMinus (u - 1) = -f1 tMinus u := fun u => by
      have := f1_add_one tMinus (u - 1); rw [sub_add_cancel] at this; linear_combination this
    simp only [theta2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show w 0 + 0 + (w 1 + 1) = (w 0 + w 1) + 1 by ring,
      show w 0 + 0 - (w 1 + 1) = (w 0 - w 1) - 1 by ring,
      f0_add_one, f1_add_one, hsub, hsub1]
    ring
  have hf1_step : ∀ w : Fin 2 → ℂ,
      theta2 (w + periodVec omega0 0 ![1, 0]) = thetaFactor omega0 ![1, 0] w * theta2 w := by
    intro w
    have hw_plus : (w + periodVec omega0 0 ![1, 0]) 0 + (w + periodVec omega0 0 ![1, 0]) 1 =
        (w 0 + w 1) + I * (tPlus : ℂ) / 2 := by
      have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
      simp only [Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tPlus]; simp
      field_simp [csqrt3_ne_zero]; ring_nf; rw [hsq]; ring
    have hw_minus : (w + periodVec omega0 0 ![1, 0]) 0 - (w + periodVec omega0 0 ![1, 0]) 1 =
        (w 0 - w 1) + I * (tMinus : ℂ) / 2 := by
      simp only [Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tMinus]; simp
      field_simp [csqrt3_ne_zero]; ring
    have hfac : Complex.exp ((Real.pi * tPlus / 4 : ℝ) - (Real.pi : ℂ) * I * (w 0 + w 1)) *
        Complex.exp ((Real.pi * tMinus / 4 : ℝ) - (Real.pi : ℂ) * I * (w 0 - w 1)) =
        thetaFactor omega0 ![1, 0] w := by
      rw [← Complex.exp_add]; unfold thetaFactor; congr 1
      have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
      simp [tPlus, tMinus, dotProduct, Matrix.mulVec, Fin.sum_univ_two, omega0_apply]
      field_simp [csqrt3_ne_zero]; ring_nf; simp only [I_sq, hsq]; ring
    unfold theta2
    rw [hw_plus, hw_minus, f0_add_half, f0_add_half, f1_add_half tPlus tPlus_pos,
      f1_add_half tMinus tMinus_pos, ← hfac]
    ring
  have hf2_step : ∀ w : Fin 2 → ℂ,
      theta2 (w + periodVec omega0 0 ![0, 1]) = thetaFactor omega0 ![0, 1] w * theta2 w := by
    intro w
    have hw_plus : (w + periodVec omega0 0 ![0, 1]) 0 + (w + periodVec omega0 0 ![0, 1]) 1 =
        (w 0 + w 1) + I * (tPlus : ℂ) / 2 := by
      have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
      simp only [Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tPlus]; simp
      field_simp [csqrt3_ne_zero]; ring_nf; rw [hsq]; ring
    have hw_minus : (w + periodVec omega0 0 ![0, 1]) 0 - (w + periodVec omega0 0 ![0, 1]) 1 =
        (w 0 - w 1) - I * (tMinus : ℂ) / 2 := by
      simp only [Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tMinus]; simp
      field_simp [csqrt3_ne_zero]; ring
    have hf0_sub : ∀ u : ℂ, f0 tMinus (u - I * (tMinus : ℂ) / 2) =
        Complex.exp ((Real.pi * tMinus / 4 : ℝ) + (Real.pi : ℂ) * I * u) * f1 tMinus u := by
      intro u
      have h := f1_add_half tMinus tMinus_pos (u - I * (tMinus : ℂ) / 2)
      rw [sub_add_cancel] at h
      rw [h, ← mul_assoc, ← Complex.exp_add]
      have hex : ((Real.pi * tMinus / 4 : ℝ) : ℂ) + (Real.pi : ℂ) * I * u +
          ((Real.pi * tMinus / 4 : ℝ) - (Real.pi : ℂ) * I * (u - I * (tMinus : ℂ) / 2)) = 0 := by
        push_cast; ring_nf; simp only [I_sq]; ring
      rw [hex, Complex.exp_zero, one_mul]
    have hf1_sub : ∀ u : ℂ, f1 tMinus (u - I * (tMinus : ℂ) / 2) =
        Complex.exp ((Real.pi * tMinus / 4 : ℝ) + (Real.pi : ℂ) * I * u) * f0 tMinus u := by
      intro u
      have h := f0_add_half tMinus (u - I * (tMinus : ℂ) / 2)
      rw [sub_add_cancel] at h
      rw [h, ← mul_assoc, ← Complex.exp_add]
      have hex : ((Real.pi * tMinus / 4 : ℝ) : ℂ) + (Real.pi : ℂ) * I * u +
          ((Real.pi * tMinus / 4 : ℝ) - (Real.pi : ℂ) * I * (u - I * (tMinus : ℂ) / 2)) = 0 := by
        push_cast; ring_nf; simp only [I_sq]; ring
      rw [hex, Complex.exp_zero, one_mul]
    have hfac : Complex.exp ((Real.pi * tPlus / 4 : ℝ) - (Real.pi : ℂ) * I * (w 0 + w 1)) *
        Complex.exp ((Real.pi * tMinus / 4 : ℝ) + (Real.pi : ℂ) * I * (w 0 - w 1)) =
        thetaFactor omega0 ![0, 1] w := by
      rw [← Complex.exp_add]; unfold thetaFactor; congr 1
      have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
      simp [tPlus, tMinus, dotProduct, Matrix.mulVec, Fin.sum_univ_two, omega0_apply]
      field_simp [csqrt3_ne_zero]; ring_nf; simp only [I_sq, hsq]; ring
    unfold theta2
    rw [hw_plus, hw_minus, f0_add_half, hf0_sub, f1_add_half tPlus tPlus_pos, hf1_sub, ← hfac]
    ring
  have hcomp : ∀ (m₁ n₁ m₂ n₂ : Fin 2 → ℤ),
      (∀ w, theta2 (w + periodVec omega0 m₁ n₁) = thetaFactor omega0 n₁ w * theta2 w) →
      (∀ w, theta2 (w + periodVec omega0 m₂ n₂) = thetaFactor omega0 n₂ w * theta2 w) →
      ∀ w, theta2 (w + periodVec omega0 (m₁ + m₂) (n₁ + n₂)) =
        thetaFactor omega0 (n₁ + n₂) w * theta2 w := by
    intro m₁ n₁ m₂ n₂ h1 h2 w
    have hpv : w + periodVec omega0 (m₁ + m₂) (n₁ + n₂) =
        (w + periodVec omega0 m₁ n₁) + periodVec omega0 m₂ n₂ := by
      rw [periodVec_add]; abel
    rw [hpv, h2, h1, ← mul_assoc, ← thetaFactor_cocycle omega0_isSymm m₁ n₁ m₂ n₂ w]
  have hneg : ∀ (m₁ n₁ : Fin 2 → ℤ),
      (∀ w, theta2 (w + periodVec omega0 m₁ n₁) = thetaFactor omega0 n₁ w * theta2 w) →
      ∀ w, theta2 (w + periodVec omega0 (-m₁) (-n₁)) =
        thetaFactor omega0 (-n₁) w * theta2 w := by
    intro m₁ n₁ h1 w
    have hback := h1 (w + periodVec omega0 (-m₁) (-n₁))
    have hsum : (w + periodVec omega0 (-m₁) (-n₁)) + periodVec omega0 m₁ n₁ = w := by
      rw [periodVec_neg]; abel
    have hcoc := thetaFactor_cocycle omega0_isSymm (-m₁) (-n₁) m₁ n₁ w
    rw [neg_add_cancel, thetaFactor_zero] at hcoc
    rw [hsum] at hback
    calc theta2 (w + periodVec omega0 (-m₁) (-n₁))
        = 1 * theta2 (w + periodVec omega0 (-m₁) (-n₁)) := (one_mul _).symm
      _ = (thetaFactor omega0 n₁ (w + periodVec omega0 (-m₁) (-n₁)) *
            thetaFactor omega0 (-n₁) w) *
            theta2 (w + periodVec omega0 (-m₁) (-n₁)) := by rw [hcoc]
      _ = thetaFactor omega0 (-n₁) w *
            (thetaFactor omega0 n₁ (w + periodVec omega0 (-m₁) (-n₁)) *
              theta2 (w + periodVec omega0 (-m₁) (-n₁))) := by ring
      _ = thetaFactor omega0 (-n₁) w * theta2 w := by rw [← hback]
  set P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop := fun a b =>
    ∀ w, theta2 (w + periodVec omega0 a b) = thetaFactor omega0 b w * theta2 w
  have hP0 : P 0 0 := fun w => by
    have : periodVec omega0 0 0 = 0 := periodVec_zero
    rw [this, add_zero, thetaFactor_zero, one_mul]
  have hind : ∀ (a b : Fin 2 → ℤ), P a b → ∀ k : ℤ, P (k • a) (k • b) := by
    intro a b hab k
    induction k using Int.induction_on with
    | zero => simpa using hP0
    | succ k ih =>
      have ha : (((k : ℤ) + 1) • a) = (k : ℤ) • a + a := (add_zsmul a _ 1).trans (by simp)
      have hb : (((k : ℤ) + 1) • b) = (k : ℤ) • b + b := (add_zsmul b _ 1).trans (by simp)
      rw [ha, hb]; exact hcomp _ _ _ _ ih hab
    | pred k ih =>
      have ha : ((-(k : ℤ) - 1) • a) = (-(k : ℤ)) • a + (-a) := by
        rw [sub_eq_add_neg, add_zsmul]; simp
      have hb : ((-(k : ℤ) - 1) • b) = (-(k : ℤ)) • b + (-b) := by
        rw [sub_eq_add_neg, add_zsmul]; simp
      rw [ha, hb]; exact hcomp _ _ _ _ ih (hneg a b hab)
  have hm1 : P ![1, 0] 0 := fun w => by
    rw [thetaFactor_zero, one_mul]
    have : periodVec omega0 ![1, 0] 0 = ![(1 : ℂ), 0] := by
      ext i; fin_cases i <;> simp [(periodVec_eval _ 0).1, (periodVec_eval _ 0).2]
    rw [this]; exact he1 w
  have hm2 : P ![0, 1] 0 := fun w => by
    rw [thetaFactor_zero, one_mul]
    have : periodVec omega0 ![0, 1] 0 = ![(0 : ℂ), 1] := by
      ext i; fin_cases i <;> simp [(periodVec_eval _ 0).1, (periodVec_eval _ 0).2]
    rw [this]; exact he2 w
  have htot := hcomp _ _ _ _
    (hcomp _ _ _ _ (hind _ _ hm1 (m 0)) (hind _ _ hm2 (m 1)))
    (hcomp _ _ _ _ (hind _ _ hf1_step (n 0)) (hind _ _ hf2_step (n 1)))
  have hma : (m 0 • ![1, 0] + m 1 • ![0, 1]) + (n 0 • (0 : Fin 2 → ℤ) + n 1 • 0) = m := by
    ext i; fin_cases i <;> simp
  have hnb : (m 0 • (0 : Fin 2 → ℤ) + m 1 • 0) + (n 0 • ![1, 0] + n 1 • ![0, 1]) = n := by
    ext i; fin_cases i <;> simp
  rw [hma, hnb] at htot
  exact htot z

private noncomputable def yShift : Fin 2 → ℂ := ![(1 : ℂ) / 4, (1 : ℂ) / 4]

private noncomputable def p0 : Fin 2 → ℂ :=
  ![(1 : ℂ) / 4 + I * (Real.sqrt 3 : ℂ) / 2, -(1 : ℂ) / 4 + I * (Real.sqrt 3 : ℂ) / 2]

private noncomputable def s1 (z : Fin 2 → ℂ) : ℂ := theta2 (z + yShift)
private noncomputable def s2 (z : Fin 2 → ℂ) : ℂ := theta2 (z - yShift)

private lemma differentiable_s1 : Differentiable ℂ s1 :=
  differentiable_theta2.comp (differentiable_id.add (differentiable_const yShift))

private lemma differentiable_s2 : Differentiable ℂ s2 :=
  differentiable_theta2.comp (differentiable_id.sub (differentiable_const yShift))

private lemma s1_period (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    s1 (z + periodVec omega0 m n) = thetaFactor omega0 n (z + yShift) * s1 z := by
  unfold s1
  rw [show z + periodVec omega0 m n + yShift = (z + yShift) + periodVec omega0 m n by
    ext i; simp; ring, theta2_period]

private lemma s2_period (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    s2 (z + periodVec omega0 m n) = thetaFactor omega0 n (z - yShift) * s2 z := by
  unfold s2
  rw [show z + periodVec omega0 m n - yShift = (z - yShift) + periodVec omega0 m n by
    ext i; simp; ring, theta2_period]

private lemma thetaFactor_shift_mul (n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    thetaFactor omega0 n (z + yShift) * thetaFactor omega0 n (z - yShift) =
      thetaFactor omega0 n z ^ 2 := by
  unfold thetaFactor
  rw [sq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]; ring

private lemma s1_decomp (z : Fin 2 → ℂ) :
    s1 z = f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1) +
      f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1) := by
  unfold s1 theta2 yShift
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3 <;> ring

private lemma s2_decomp (z : Fin 2 → ℂ) :
    s2 z = f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1) -
      f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1) := by
  unfold s2 theta2 yShift
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw : z 0 - 1 / 4 + (z 1 - 1 / 4) = (z 0 + z 1 + 1 / 2) - 1 := by ring
  have hv : z 0 - 1 / 4 - (z 1 - 1 / 4) = z 0 - z 1 := by ring
  have hf0s : f0 tPlus ((z 0 + z 1 + 1 / 2) - 1) = f0 tPlus (z 0 + z 1 + 1 / 2) := by
    have := f0_add_one tPlus ((z 0 + z 1 + 1 / 2) - 1); rw [sub_add_cancel] at this; exact this.symm
  have hf1s : f1 tPlus ((z 0 + z 1 + 1 / 2) - 1) = -f1 tPlus (z 0 + z 1 + 1 / 2) := by
    have := f1_add_one tPlus ((z 0 + z 1 + 1 / 2) - 1)
    rw [sub_add_cancel] at this; linear_combination this
  rw [hw, hv, hf0s, hf1s]; ring

private lemma s1_neg (z : Fin 2 → ℂ) : s1 (-z) = s2 z := by
  unfold s1 s2
  rw [← theta2_neg (z - yShift)]; congr 1; ext i; simp; ring

private lemma s2_neg (z : Fin 2 → ℂ) : s2 (-z) = s1 z := by
  exact (s1_neg (-z)).symm.trans (by rw [neg_neg])

private lemma quotMap_eq_iff (z w : Fin 2 → ℂ) :
    quotMap omega0 z = quotMap omega0 w ↔ ∃ m n : Fin 2 → ℤ, z - w = periodVec omega0 m n := by
  change QuotientAddGroup.mk z = QuotientAddGroup.mk w ↔ _
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    have : z - w = -(-z + w) := by abel
    rw [this, h, periodVec_neg]
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    have : -z + w = -(z - w) := by abel
    rw [this, h, periodVec_neg]

private lemma p0_ne_neg_p0_quot : quotMap omega0 p0 ≠ quotMap omega0 (-p0) := by
  intro h
  obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff p0 (-p0)).mp h
  have hre := congr_arg (fun v : Fin 2 → ℂ => (v 0).re) hmn
  have h0 := congr_fun hmn 0
  simp only [Pi.sub_apply, Pi.neg_apply, (periodVec_eval m n).1, p0] at h0
  have hre' := congr_arg Complex.re h0
  simp [div_eq_mul_inv] at hre'; clear hre; rename' hre' => hre
  have : 2 * m 0 = 1 := by
    exact_mod_cast (show 2 * (m 0 : ℝ) = 1 by linarith)
  omega

private lemma s1_s2_p0 : s1 p0 = 0 ∧ s2 p0 = 0 := by
  have hf0z : f0 tPlus (p0 0 + p0 1 + 1 / 2) = 0 := by
    rw [f0_eq_zero_iff tPlus tPlus_pos]
    refine ⟨0, 0, ?_⟩
    simp [p0, tPlus]; ring
  have hf1z : f1 tMinus (p0 0 - p0 1) = 0 := by
    rw [f1_eq_zero_iff tMinus tMinus_pos]
    refine ⟨0, 0, ?_⟩
    simp [p0, tMinus]; ring
  rw [s1_decomp, s2_decomp, hf0z, hf1z]; simp

private lemma s1_s2_zero_iff (z : Fin 2 → ℂ) :
    (s1 z = 0 ∧ s2 z = 0) ↔
      (quotMap omega0 z = quotMap omega0 p0 ∨ quotMap omega0 z = quotMap omega0 (-p0)) := by
  have hcaseA : ∀ u : Fin 2 → ℂ,
      f0 tPlus (u 0 + u 1 + 1 / 2) = 0 → f1 tMinus (u 0 - u 1) = 0 →
      quotMap omega0 u = quotMap omega0 p0 ∨ quotMap omega0 u = quotMap omega0 (-p0) := by
    intro u hA hD
    obtain ⟨m1, n1, hm1⟩ := (f0_eq_zero_iff tPlus tPlus_pos _).mp hA
    obtain ⟨m2, n2, hm2⟩ := (f1_eq_zero_iff tMinus tMinus_pos _).mp hD
    have hw : u 0 + u 1 = (m1 : ℂ) + (2 * (n1 : ℂ) + 1) * I * (Real.sqrt 3 : ℂ) := by
      simp only [tPlus, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm1
      linear_combination hm1
    have hv : u 0 - u 1 = ((m2 : ℂ) + 1 / 2) + 2 * (n2 : ℂ) * I / (Real.sqrt 3 : ℂ) := by
      simp only [tMinus, Complex.ofReal_div, Complex.ofReal_ofNat] at hm2
      calc u 0 - u 1 = (m2 : ℂ) + 1 / 2 + (n2 : ℂ) * (I * (2 / (Real.sqrt 3 : ℂ))) := hm2
        _ = ((m2 : ℂ) + 1 / 2) + 2 * (n2 : ℂ) * I / (Real.sqrt 3 : ℂ) := by ring
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
    by_cases hpar : (m1 + m2) % 2 = 0
    · left
      rw [quotMap_eq_iff]
      set a0 : ℤ := (m1 + m2) / 2
      set a1 : ℤ := (m1 - m2) / 2
      have ha0 : (m1 : ℂ) + (m2 : ℂ) = 2 * (a0 : ℂ) := by exact_mod_cast (by omega : m1 + m2 = 2 * a0)
      have ha1 : (m1 : ℂ) - (m2 : ℂ) = 2 * (a1 : ℂ) := by exact_mod_cast (by omega : m1 - m2 = 2 * a1)
      refine ⟨![a0, a1], ![n1 + n2, n1 - n2], ?_⟩
      ext i; fin_cases i
      · show u 0 - p0 0 = periodVec omega0 ![a0, a1] ![n1 + n2, n1 - n2] 0
        rw [(periodVec_eval _ _).1]; simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_add, Int.cast_sub]
        have hu0 : u 0 = ((u 0 + u 1) + (u 0 - u 1)) / 2 := by ring
        rw [hu0, hw, hv, ← show ((m1 : ℂ) + (m2 : ℂ)) / 2 = (a0 : ℂ) by linear_combination ha0 / 2]
        field_simp [csqrt3_ne_zero]; ring_nf; simp only [hsq]; ring
      · show u 1 - p0 1 = periodVec omega0 ![a0, a1] ![n1 + n2, n1 - n2] 1
        rw [(periodVec_eval _ _).2]; simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_add, Int.cast_sub]
        have hu1 : u 1 = ((u 0 + u 1) - (u 0 - u 1)) / 2 := by ring
        rw [hu1, hw, hv, ← show ((m1 : ℂ) - (m2 : ℂ)) / 2 = (a1 : ℂ) by linear_combination ha1 / 2]
        field_simp [csqrt3_ne_zero]; ring_nf; simp only [hsq]; ring
    · right
      rw [quotMap_eq_iff]
      set a0 : ℤ := (m1 + m2 + 1) / 2
      set a1 : ℤ := (m1 - m2 - 1) / 2
      have ha0 : (m1 : ℂ) + (m2 : ℂ) + 1 = 2 * (a0 : ℂ) := by
        exact_mod_cast (by omega : m1 + m2 + 1 = 2 * a0)
      have ha1 : (m1 : ℂ) - (m2 : ℂ) - 1 = 2 * (a1 : ℂ) := by
        exact_mod_cast (by omega : m1 - m2 - 1 = 2 * a1)
      refine ⟨![a0, a1], ![n1 + n2 + 1, n1 - n2 + 1], ?_⟩
      ext i; fin_cases i
      · show u 0 - (-p0 0) = periodVec omega0 ![a0, a1] ![n1 + n2 + 1, n1 - n2 + 1] 0
        rw [(periodVec_eval _ _).1]; simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_add, Int.cast_sub, Int.cast_one]
        have hu0 : u 0 = ((u 0 + u 1) + (u 0 - u 1)) / 2 := by ring
        rw [hu0, hw, hv,
          ← show ((m1 : ℂ) + (m2 : ℂ) + 1) / 2 = (a0 : ℂ) by linear_combination ha0 / 2]
        field_simp [csqrt3_ne_zero]; ring_nf; simp only [hsq]; ring
      · show u 1 - (-p0 1) = periodVec omega0 ![a0, a1] ![n1 + n2 + 1, n1 - n2 + 1] 1
        rw [(periodVec_eval _ _).2]; simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_add, Int.cast_sub, Int.cast_one]
        have hu1 : u 1 = ((u 0 + u 1) - (u 0 - u 1)) / 2 := by ring
        rw [hu1, hw, hv,
          ← show ((m1 : ℂ) - (m2 : ℂ) - 1) / 2 = (a1 : ℂ) by linear_combination ha1 / 2]
        field_simp [csqrt3_ne_zero]; ring_nf; simp only [hsq]; ring
  constructor
  · rintro ⟨h1, h2⟩
    rw [s1_decomp] at h1; rw [s2_decomp] at h2
    have hab : f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1) = 0 := by
      linear_combination (1 / 2 : ℂ) * (h1 + h2)
    have hcd : f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1) = 0 := by
      linear_combination (1 / 2 : ℂ) * (h1 - h2)
    rcases mul_eq_zero.mp hab with hA | hB <;> rcases mul_eq_zero.mp hcd with hC | hD
    · exact absurd ⟨hA, hC⟩ (not_f0_and_f1_zero tPlus tPlus_pos _)
    · exact hcaseA z hA hD
    · set z' : Fin 2 → ℂ := z + periodVec omega0 0 ![0, 1]
      have hzq : quotMap omega0 z' = quotMap omega0 z :=
        (quotMap_eq_iff z' z).mpr ⟨0, ![0, 1], by simp [z']⟩
      have hw' : z' 0 + z' 1 + 1 / 2 = (z 0 + z 1 + 1 / 2) + I * (tPlus : ℂ) / 2 := by
        have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
        simp only [z', Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tPlus]; simp
        field_simp [csqrt3_ne_zero]; ring_nf; rw [hsq]; ring
      have hv' : z' 0 - z' 1 = (z 0 - z 1) - I * (tMinus : ℂ) / 2 := by
        simp only [z', Pi.add_apply, (periodVec_eval 0 _).1, (periodVec_eval 0 _).2, tMinus]; simp
        field_simp [csqrt3_ne_zero]; ring
      have hA' : f0 tPlus (z' 0 + z' 1 + 1 / 2) = 0 := by
        rw [hw', f0_add_half, hC, mul_zero]
      have hD' : f1 tMinus (z' 0 - z' 1) = 0 := by
        obtain ⟨m2, n2, hm2⟩ := (f0_eq_zero_iff tMinus tMinus_pos _).mp hB
        rw [hv', f1_eq_zero_iff tMinus tMinus_pos]
        exact ⟨m2, n2, by linear_combination hm2⟩
      rw [← hzq]; exact hcaseA z' hA' hD'
    · exact absurd ⟨hB, hD⟩ (not_f0_and_f1_zero tMinus tMinus_pos _)
  · have hprop : ∀ q : Fin 2 → ℂ, s1 q = 0 ∧ s2 q = 0 →
        quotMap omega0 z = quotMap omega0 q → s1 z = 0 ∧ s2 z = 0 := by
      intro q ⟨hq1, hq2⟩ heq
      obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z q).mp heq
      have hz : z = q + periodVec omega0 m n := eq_add_of_sub_eq' hmn
      rw [hz, s1_period, s2_period, hq1, hq2, mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    rintro (hp | hnp)
    · exact hprop p0 s1_s2_p0 hp
    · exact hprop (-p0) ⟨by rw [s1_neg]; exact s1_s2_p0.2, by rw [s2_neg]; exact s1_s2_p0.1⟩ hnp

private noncomputable def sPair (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![s1 z, s2 z]

private lemma contDiff_sPair : ContDiff ℂ (2 : ℕ) sPair := by
  have hw1 : ContDiff ℂ (2 : ℕ) (fun z : Fin 2 → ℂ => z 0 + z 1 + 1 / 2) :=
    ((contDiff_apply ℂ ℂ 0).add (contDiff_apply ℂ ℂ 1)).add contDiff_const
  have hv : ContDiff ℂ (2 : ℕ) (fun z : Fin 2 → ℂ => z 0 - z 1) :=
    (contDiff_apply ℂ ℂ 0).sub (contDiff_apply ℂ ℂ 1)
  have hAB : ContDiff ℂ (2 : ℕ)
      (fun z : Fin 2 → ℂ => f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1)) :=
    ((differentiable_f0 tPlus tPlus_pos).contDiff.comp hw1).mul
      ((differentiable_f0 tMinus tMinus_pos).contDiff.comp hv)
  have hCD : ContDiff ℂ (2 : ℕ)
      (fun z : Fin 2 → ℂ => f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1)) :=
    ((differentiable_f1 tPlus tPlus_pos).contDiff.comp hw1).mul
      ((differentiable_f1 tMinus tMinus_pos).contDiff.comp hv)
  have hs1 : ContDiff ℂ (2 : ℕ) s1 :=
    (show s1 = fun z => f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1) +
        f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1) from funext s1_decomp) ▸ hAB.add hCD
  have hs2 : ContDiff ℂ (2 : ℕ) s2 :=
    (show s2 = fun z => f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1) -
        f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1) from funext s2_decomp) ▸ hAB.sub hCD
  exact contDiff_pi.mpr fun i => by fin_cases i; exact hs1; exact hs2

private lemma exists_local_biholo_sPair (q : Fin 2 → ℂ) (hq : q = p0 ∨ q = -p0) :
    ∃ (U : Set (Fin 2 → ℂ)) (ε : ℝ) (ψ : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
      IsOpen U ∧ q ∈ U ∧ 0 < ε ∧
      Set.MapsTo sPair U (Metric.ball 0 ε) ∧
      Set.MapsTo ψ (Metric.ball 0 ε) U ∧
      (∀ z ∈ U, ψ (sPair z) = z) ∧
      (∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε, sPair (ψ u) = u) ∧
      sPair q = 0 ∧ ψ 0 = q ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 ε) := by
  have hp_fderiv : ∃ L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ),
      ∀ q' : Fin 2 → ℂ, q' = p0 → HasStrictFDerivAt sPair (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) q' := by
    set wp : ℂ := p0 0 + p0 1 + 1 / 2
    set vp : ℂ := p0 0 - p0 1
    have hwp : wp = ((0 : ℤ) + 1 / 2) + ((0 : ℤ) + 1 / 2) * (I * (tPlus : ℂ)) := by
      simp [wp, p0, tPlus]; ring
    have hvp : vp = ((0 : ℤ) + 1 / 2) + ((0 : ℤ) : ℂ) * (I * (tMinus : ℂ)) := by
      simp [vp, p0, tMinus]; ring
    have hA0 : f0 tPlus wp = 0 := (f0_eq_zero_iff tPlus tPlus_pos wp).mpr ⟨0, 0, hwp⟩
    have hD0 : f1 tMinus vp = 0 := (f1_eq_zero_iff tMinus tMinus_pos vp).mpr ⟨0, 0, hvp⟩
    have hBne : f0 tMinus vp ≠ 0 := fun h => not_f0_and_f1_zero tMinus tMinus_pos vp ⟨h, hD0⟩
    have hCne : f1 tPlus wp ≠ 0 := fun h => not_f0_and_f1_zero tPlus tPlus_pos wp ⟨hA0, h⟩
    have hA'ne : deriv (f0 tPlus) wp ≠ 0 := by
      change deriv (theta1D tPlus) wp ≠ 0
      rw [hwp]; exact deriv_theta1D_at_any_zero tPlus tPlus_pos 0 0
    have hD'ne : deriv (f1 tMinus) vp ≠ 0 := by
      rw [hvp]; exact deriv_f1_at_zero_ne_zero tMinus tMinus_pos 0 0
    set α : ℂ := deriv (f0 tPlus) wp * f0 tMinus vp
    set β : ℂ := f1 tPlus wp * deriv (f1 tMinus) vp
    have hα : α ≠ 0 := mul_ne_zero hA'ne hBne
    have hβ : β ≠ 0 := mul_ne_zero hCne hD'ne
    set L0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
    set L1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
    set Lsum : (Fin 2 → ℂ) →L[ℂ] ℂ := L0 + L1
    set Ldif : (Fin 2 → ℂ) →L[ℂ] ℂ := L0 - L1
    set d1 : (Fin 2 → ℂ) →L[ℂ] ℂ := α • Lsum + β • Ldif
    set d2 : (Fin 2 → ℂ) →L[ℂ] ℂ := α • Lsum - β • Ldif
    set Lfwd : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![d1, d2]
    set Linv : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi
      ![((4 * α)⁻¹ • Lsum + (4 * β)⁻¹ • Ldif), ((4 * α)⁻¹ • Lsum - (4 * β)⁻¹ • Ldif)]
    set Leq : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse Lfwd Linv
      (fun h => by
        ext i; fin_cases i <;>
          simp [Lfwd, Linv, d1, d2, Lsum, Ldif, L0, L1] <;> field_simp [hα, hβ] <;> ring)
      (fun u => by
        ext i; fin_cases i <;>
          simp [Lfwd, Linv, d1, d2, Lsum, Ldif, L0, L1] <;> field_simp [hα, hβ] <;> ring)
    refine ⟨Leq, fun q' hq' => ?_⟩
    subst hq'
    have hstrict : HasStrictFDerivAt sPair (fderiv ℂ sPair p0) p0 :=
      (contDiff_sPair.contDiffAt.of_le one_le_two).hasStrictFDerivAt one_ne_zero
    have hfd_w : HasFDerivAt (fun z : Fin 2 → ℂ => z 0 + z 1 + 1 / 2) Lsum p0 :=
      ((L0.hasFDerivAt (x := p0)).add (L1.hasFDerivAt (x := p0))).add_const ((1 : ℂ) / 2)
    have hfd_v : HasFDerivAt (fun z : Fin 2 → ℂ => z 0 - z 1) Ldif p0 :=
      L0.hasFDerivAt.sub L1.hasFDerivAt
    have hfd_AB : HasFDerivAt
        (fun z : Fin 2 → ℂ => f0 tPlus (z 0 + z 1 + 1 / 2) * f0 tMinus (z 0 - z 1))
        (α • Lsum) p0 := by
      have h1 := ((differentiable_f0 tPlus tPlus_pos wp).hasDerivAt.comp_hasFDerivAt p0 hfd_w)
      have h2 := ((differentiable_f0 tMinus tMinus_pos vp).hasDerivAt.comp_hasFDerivAt p0 hfd_v)
      refine (h1.mul h2).congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul]
      change f0 tPlus wp * (deriv (f0 tMinus) vp * Ldif h) +
        f0 tMinus vp * (deriv (f0 tPlus) wp * Lsum h) = α * Lsum h
      rw [hA0]; dsimp only [α]; ring
    have hfd_CD : HasFDerivAt
        (fun z : Fin 2 → ℂ => f1 tPlus (z 0 + z 1 + 1 / 2) * f1 tMinus (z 0 - z 1))
        (β • Ldif) p0 := by
      have h1 := ((differentiable_f1 tPlus tPlus_pos wp).hasDerivAt.comp_hasFDerivAt p0 hfd_w)
      have h2 := ((differentiable_f1 tMinus tMinus_pos vp).hasDerivAt.comp_hasFDerivAt p0 hfd_v)
      refine (h1.mul h2).congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul]
      change f1 tPlus wp * (deriv (f1 tMinus) vp * Ldif h) +
        f1 tMinus vp * (deriv (f1 tPlus) wp * Lsum h) = β * Ldif h
      rw [hD0]; dsimp only [β]; ring
    have hfd1 : HasFDerivAt s1 d1 p0 :=
      (hfd_AB.add hfd_CD).congr_of_eventuallyEq (Eventually.of_forall fun z => s1_decomp z)
    have hfd2 : HasFDerivAt s2 d2 p0 :=
      (hfd_AB.sub hfd_CD).congr_of_eventuallyEq (Eventually.of_forall fun z => s2_decomp z)
    have hfd : HasFDerivAt sPair Lfwd p0 := hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hfd1
      · exact hfd2
    have heqL : fderiv ℂ sPair p0 = (Leq : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := hfd.fderiv
    rwa [heqL] at hstrict
  rcases hp_fderiv with ⟨Lp, hLp⟩
  have hq_fderiv : ∃ L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ),
      HasStrictFDerivAt sPair (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) q ∧ sPair q = 0 := by
    rcases hq with rfl | rfl
    · exact ⟨Lp, hLp p0 rfl, funext fun i => by
        fin_cases i <;> simp [sPair, s1_s2_p0.1, s1_s2_p0.2]⟩
    · set swap : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
        ContinuousLinearEquiv.equivOfInverse
          (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0])
          (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0])
          (fun u => by ext i; fin_cases i <;> rfl)
          (fun u => by ext i; fin_cases i <;> rfl)
      have heq_neg : sPair = fun z => swap (sPair (-z)) := by
        ext z i; fin_cases i <;> simp [sPair, swap, s1_neg, s2_neg]
      set Lneg : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
        (ContinuousLinearEquiv.neg ℂ).trans (Lp.trans swap)
      have hst : HasStrictFDerivAt (fun z => swap (sPair (-z)))
          (Lneg : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (-p0) := by
        have h1 : HasStrictFDerivAt (fun z : Fin 2 → ℂ => -z)
            (-(ContinuousLinearMap.id ℂ (Fin 2 → ℂ))) (-p0) := hasStrictFDerivAt_id (-p0) |>.neg
        have h2 : HasStrictFDerivAt sPair (Lp : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (- -p0) :=
          by rw [neg_neg]; exact hLp p0 rfl
        have h3 := swap.hasStrictFDerivAt.comp (-p0) (h2.comp (-p0) h1)
        refine h3.congr_fderiv ?_
        ext h i; fin_cases i <;> rfl
      rw [← heq_neg] at hst
      exact ⟨Lneg, hst, funext fun i => by
        fin_cases i <;> simp [sPair, s1_neg, s2_neg, s1_s2_p0.1, s1_s2_p0.2]⟩
  rcases hq_fderiv with ⟨Lq, hst, hq0⟩
  have hcont : ContDiff ℂ (2 : ℕ) sPair := contDiff_sPair
  have hdiff_at : ∀ᶠ z in 𝓝 q,
      ∃ Lz : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ),
        HasStrictFDerivAt sPair (Lz : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) z := by
    have hopen_inv : ∀ᶠ z in 𝓝 q, ContinuousLinearMap.IsInvertible (fderiv ℂ sPair z) := by
      have hfd_cont : Continuous (fderiv ℂ sPair) := hcont.continuous_fderiv (by simp)
      let det2 : ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) → ℂ :=
        fun T => T ![1, 0] 0 * T ![0, 1] 1 - T ![1, 0] 1 * T ![0, 1] 0
      have hev : ∀ (v : Fin 2 → ℂ) (i : Fin 2),
          Continuous (fun T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) => T v i) :=
        fun v i => (continuous_apply i).comp
          (ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) v).continuous
      have hdet_cont : Continuous (fun z => det2 (fderiv ℂ sPair z)) :=
        (((hev ![1, 0] 0).mul (hev ![0, 1] 1)).sub
          ((hev ![1, 0] 1).mul (hev ![0, 1] 0))).comp hfd_cont
      have hvec : ∀ (T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (v : Fin 2 → ℂ),
          T v = v 0 • T ![1, 0] + v 1 • T ![0, 1] := fun T v => by
        rw [← T.map_smul, ← T.map_smul, ← T.map_add]
        exact congr_arg T (funext fun i => by fin_cases i <;> simp)
      have hdet_q : det2 (fderiv ℂ sPair q) ≠ 0 := by
        rw [hst.hasFDerivAt.fderiv]; intro hd0
        set a := Lq ![1, 0] 0; set b := Lq ![0, 1] 1
        set c := Lq ![1, 0] 1; set d := Lq ![0, 1] 0
        have hzero : ∀ v : Fin 2 → ℂ, Lq v = 0 → v = 0 :=
          fun v hv => Lq.injective (hv.trans (map_zero Lq).symm)
        by_cases ha : a = 0
        · have hc : c ≠ 0 := fun hc0 => by
            have := congr_fun (hzero ![1, 0] (funext fun i => by
              fin_cases i; exact ha; exact hc0)) 0
            exact one_ne_zero this
          have hd : d = 0 := (mul_eq_zero.mp (by
            have : a * b - c * d = 0 := hd0; rw [ha, zero_mul, zero_sub, neg_eq_zero] at this
            exact this)).resolve_left hc
          have hker : Lq ![-b, c] = 0 := by
            change (Lq : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ![-b, c] = 0
            rw [hvec]; ext i; fin_cases i
            · change -b * a + c * d = 0; rw [ha, hd]; ring
            · change -b * c + c * b = 0; ring
          exact hc (congr_fun (hzero ![-b, c] hker) 1)
        · have hd0' : a * b - c * d = 0 := hd0
          have hker : Lq ![-d, a] = 0 := by
            change (Lq : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ![-d, a] = 0
            rw [hvec]; ext i; fin_cases i
            · change -d * a + a * d = 0; ring
            · change -d * c + a * b = 0; linear_combination hd0'
          exact ha (congr_fun (hzero ![-d, a] hker) 1)
      refine (hdet_cont.continuousAt.eventually_ne hdet_q).mono fun z hdz => ?_
      set T := fderiv ℂ sPair z
      set Δ := det2 T
      let Slin : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun w => ![Δ⁻¹ * (T ![0, 1] 1 * w 0 - T ![0, 1] 0 * w 1),
                              Δ⁻¹ * (-T ![1, 0] 1 * w 0 + T ![1, 0] 0 * w 1)]
          map_add' := fun w₁ w₂ => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r w => by ext i; fin_cases i <;> simp <;> ring }
      let e : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
        { toLinearMap := T.toLinearMap
          invFun := Slin
          left_inv := fun v => by
            have hv := hvec T v
            have h0 : (T v) 0 = v 0 * T ![1, 0] 0 + v 1 * T ![0, 1] 0 := by
              simpa using congr_fun hv 0
            have h1 : (T v) 1 = v 0 * T ![1, 0] 1 + v 1 * T ![0, 1] 1 := by
              simpa using congr_fun hv 1
            have hΔ : T ![1, 0] 0 * T ![0, 1] 1 - T ![1, 0] 1 * T ![0, 1] 0 = Δ := rfl
            ext i; fin_cases i
            · change Δ⁻¹ * (T ![0, 1] 1 * (T v) 0 - T ![0, 1] 0 * (T v) 1) = v 0
              rw [h0, h1, show T ![0, 1] 1 * (v 0 * T ![1, 0] 0 + v 1 * T ![0, 1] 0) -
                T ![0, 1] 0 * (v 0 * T ![1, 0] 1 + v 1 * T ![0, 1] 1) = Δ * v 0 by
                rw [← hΔ]; ring, inv_mul_cancel_left₀ hdz]
            · change Δ⁻¹ * (-T ![1, 0] 1 * (T v) 0 + T ![1, 0] 0 * (T v) 1) = v 1
              rw [h0, h1, show -T ![1, 0] 1 * (v 0 * T ![1, 0] 0 + v 1 * T ![0, 1] 0) +
                T ![1, 0] 0 * (v 0 * T ![1, 0] 1 + v 1 * T ![0, 1] 1) = Δ * v 1 by
                rw [← hΔ]; ring, inv_mul_cancel_left₀ hdz]
          right_inv := fun w => by
            have hΔ : T ![1, 0] 0 * T ![0, 1] 1 - T ![1, 0] 1 * T ![0, 1] 0 = Δ := rfl
            change T (Slin w) = w; rw [hvec]
            ext i; fin_cases i
            · change Δ⁻¹ * (T ![0, 1] 1 * w 0 - T ![0, 1] 0 * w 1) * T ![1, 0] 0 +
                Δ⁻¹ * (-T ![1, 0] 1 * w 0 + T ![1, 0] 0 * w 1) * T ![0, 1] 0 = w 0
              rw [show Δ⁻¹ * (T ![0, 1] 1 * w 0 - T ![0, 1] 0 * w 1) * T ![1, 0] 0 +
                Δ⁻¹ * (-T ![1, 0] 1 * w 0 + T ![1, 0] 0 * w 1) * T ![0, 1] 0 =
                Δ⁻¹ * (Δ * w 0) by rw [← hΔ]; ring, inv_mul_cancel_left₀ hdz]
            · change Δ⁻¹ * (T ![0, 1] 1 * w 0 - T ![0, 1] 0 * w 1) * T ![1, 0] 1 +
                Δ⁻¹ * (-T ![1, 0] 1 * w 0 + T ![1, 0] 0 * w 1) * T ![0, 1] 1 = w 1
              rw [show Δ⁻¹ * (T ![0, 1] 1 * w 0 - T ![0, 1] 0 * w 1) * T ![1, 0] 1 +
                Δ⁻¹ * (-T ![1, 0] 1 * w 0 + T ![1, 0] 0 * w 1) * T ![0, 1] 1 =
                Δ⁻¹ * (Δ * w 1) by rw [← hΔ]; ring, inv_mul_cancel_left₀ hdz] }
      exact ⟨e.toContinuousLinearEquiv, rfl⟩
    refine hopen_inv.mono fun z ⟨Lz, hLz⟩ => ⟨Lz, ?_⟩
    have hs : HasStrictFDerivAt sPair (fderiv ℂ sPair z) z :=
      ((hcont.contDiffAt (x := z)).of_le one_le_two).hasStrictFDerivAt one_ne_zero
    rwa [← hLz] at hs
  obtain ⟨W, hW_sub, hW_open, hqW⟩ := eventually_nhds_iff.mp hdiff_at
  set φ := hst.toOpenPartialHomeomorph sPair
  have hq_src : q ∈ φ.source := hst.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Fin 2 → ℂ) ∈ φ.target := by rw [← hq0]; exact φ.map_source hq_src
  set S : Set (Fin 2 → ℂ) := φ.source ∩ W
  have hS_open : IsOpen S := φ.open_source.inter hW_open
  have hqS : q ∈ S := ⟨hq_src, hqW⟩
  have hpre_open : IsOpen (φ.target ∩ φ.symm ⁻¹' S) :=
    φ.symm.continuousOn.isOpen_inter_preimage φ.open_target hS_open
  have h0_pre : (0 : Fin 2 → ℂ) ∈ φ.target ∩ φ.symm ⁻¹' S := by
    refine ⟨h0_tgt, ?_⟩
    have : φ.symm 0 = q := by
      rw [← hq0]; exact φ.left_inv hq_src
    rw [Set.mem_preimage, this]; exact hqS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  set U : Set (Fin 2 → ℂ) := S ∩ φ ⁻¹' Metric.ball 0 ε
  have hU_open : IsOpen U :=
    (φ.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hS_open Metric.isOpen_ball
  have hφ_eq : (φ : (Fin 2 → ℂ) → (Fin 2 → ℂ)) = sPair := rfl
  have hqU : q ∈ U := ⟨hqS, by simp [hφ_eq, hq0, hε]⟩
  have hsymm0 : φ.symm 0 = q := by rw [← hq0]; exact φ.left_inv hq_src
  refine ⟨U, ε, φ.symm, hU_open, hqU, hε,
    fun z hz => hz.2,
    fun u hu => ⟨(hball hu).2, by
      show φ (φ.symm u) ∈ Metric.ball 0 ε
      rw [φ.right_inv (hball hu).1]; exact hu⟩,
    fun z hz => φ.left_inv hz.1.1,
    fun u hu => φ.right_inv (hball hu).1,
    hq0, hsymm0, ?_⟩
  intro u hu
  set z : Fin 2 → ℂ := φ.symm u
  have hzS : z ∈ S := (hball hu).2
  obtain ⟨Lz, hLz⟩ := hW_sub z hzS.2
  have hinv_fderiv : HasFDerivAt φ.symm (Lz.symm : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) u := by
    refine HasFDerivAt.of_local_left_inverse (φ.symm.continuousOn.continuousAt
      (φ.open_target.mem_nhds (hball hu).1)) hLz.hasFDerivAt ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
    exact φ.right_inv (hball hw).1
  exact hinv_fderiv.differentiableAt.differentiableWithinAt

/-! ### Section 4: Local trivializing balls on `A_{Ω₀}` and 2D holomorphic division -/

private lemma periodLattice_norm_ge {v : Fin 2 → ℂ}
    (hv : v ∈ periodLattice omega0) (hne : v ≠ 0) : (1 : ℝ) / 2 ≤ ‖v‖ := by
  rcases hv with ⟨m, n, rfl⟩
  by_cases hn : n = 0
  · subst hn
    have hm : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hc; push Not at hc
      apply hne; ext i; fin_cases i <;> simp [(periodVec_eval m 0).1, (periodVec_eval m 0).2, hc]
    rcases hm with h0 | h1
    · have h1le : (1 : ℝ) ≤ ‖periodVec omega0 m 0 0‖ := by
        have : periodVec omega0 m 0 0 = (m 0 : ℂ) := by simp [(periodVec_eval m 0).1]
        rw [this, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h0
      exact le_trans (by norm_num) (le_trans h1le (norm_le_pi_norm _ 0))
    · have h1le : (1 : ℝ) ≤ ‖periodVec omega0 m 0 1‖ := by
        have : periodVec omega0 m 0 1 = (m 1 : ℂ) := by simp [(periodVec_eval m 0).2]
        rw [this, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h1
      exact le_trans (by norm_num) (le_trans h1le (norm_le_pi_norm _ 1))
  · have hnne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra hc; push Not at hc
      exact hn (funext fun i => by fin_cases i <;> simp [hc])
    set k0 : ℤ := 2 * n 0 + n 1
    set k1 : ℤ := n 0 + 2 * n 1
    have hkne : k0 ≠ 0 ∨ k1 ≠ 0 := by omega
    have hsqrt : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 3 :=
      one_div_le_one_div_of_le sqrt3_pos hsqrt
    rcases hkne with hk0 | hk1
    · have him : |(periodVec omega0 m n 0).im| = |(k0 : ℝ)| / Real.sqrt 3 := by
        have hinv : Real.sqrt 3 * 3⁻¹ = (Real.sqrt 3)⁻¹ := by
          field_simp [sqrt3_ne_zero]; exact sqrt3_sq
        have hv : (periodVec omega0 m n 0).im = (k0 : ℝ) / Real.sqrt 3 := by
          simp [(periodVec_eval m n).1, div_eq_mul_inv, hinv]
          dsimp [k0]; push_cast; ring
        rw [hv, abs_div, abs_of_pos sqrt3_pos]
      have h1k : (1 : ℝ) ≤ |(k0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      calc (1 : ℝ) / 2 ≤ 1 / Real.sqrt 3 := hinv
        _ ≤ |(k0 : ℝ)| / Real.sqrt 3 := div_le_div_of_nonneg_right h1k sqrt3_pos.le
        _ = |(periodVec omega0 m n 0).im| := him.symm
        _ ≤ ‖periodVec omega0 m n 0‖ := Complex.abs_im_le_norm _
        _ ≤ ‖periodVec omega0 m n‖ := norm_le_pi_norm _ 0
    · have him : |(periodVec omega0 m n 1).im| = |(k1 : ℝ)| / Real.sqrt 3 := by
        have hinv : Real.sqrt 3 * 3⁻¹ = (Real.sqrt 3)⁻¹ := by
          field_simp [sqrt3_ne_zero]; exact sqrt3_sq
        have hv : (periodVec omega0 m n 1).im = (k1 : ℝ) / Real.sqrt 3 := by
          simp [(periodVec_eval m n).2, div_eq_mul_inv, hinv]
          dsimp [k1]; push_cast; ring
        rw [hv, abs_div, abs_of_pos sqrt3_pos]
      have h1k : (1 : ℝ) ≤ |(k1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk1
      calc (1 : ℝ) / 2 ≤ 1 / Real.sqrt 3 := hinv
        _ ≤ |(k1 : ℝ)| / Real.sqrt 3 := div_le_div_of_nonneg_right h1k sqrt3_pos.le
        _ = |(periodVec omega0 m n 1).im| := him.symm
        _ ≤ ‖periodVec omega0 m n 1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖periodVec omega0 m n‖ := norm_le_pi_norm _ 1

private lemma periodVec_inj {m₁ n₁ m₂ n₂ : Fin 2 → ℤ}
    (h : periodVec omega0 m₁ n₁ = periodVec omega0 m₂ n₂) : m₁ = m₂ ∧ n₁ = n₂ := by
  have him0 := congr_arg (fun v : Fin 2 → ℂ => (v 0).im) h
  have him1 := congr_arg (fun v : Fin 2 → ℂ => (v 1).im) h
  simp only [(periodVec_eval m₁ n₁).1, (periodVec_eval m₂ n₂).1, div_eq_mul_inv] at him0
  simp only [(periodVec_eval m₁ n₁).2, (periodVec_eval m₂ n₂).2, div_eq_mul_inv] at him1
  simp at him0 him1
  have h1 : 2 * (n₁ 0 : ℝ) + (n₁ 1 : ℝ) = 2 * (n₂ 0 : ℝ) + (n₂ 1 : ℝ) := by linarith
  have h2 : (n₁ 0 : ℝ) + 2 * (n₁ 1 : ℝ) = (n₂ 0 : ℝ) + 2 * (n₂ 1 : ℝ) := by linarith
  have h1z : 2 * n₁ 0 + n₁ 1 = 2 * n₂ 0 + n₂ 1 := by exact_mod_cast h1
  have h2z : n₁ 0 + 2 * n₁ 1 = n₂ 0 + 2 * n₂ 1 := by exact_mod_cast h2
  have hn : n₁ = n₂ := funext fun i => by fin_cases i <;> simp <;> omega
  subst hn
  have hm : m₁ = m₂ := funext fun i => by
    have hre := congr_arg (fun v : Fin 2 → ℂ => (v i).re) h
    simp [periodVec] at hre; exact_mod_cast hre
  exact ⟨hm, rfl⟩

private lemma isOpen_quotMap_image {S : Set (Fin 2 → ℂ)} (hS : IsOpen S) :
    IsOpen (quotMap omega0 '' S) := by
  change IsOpen (quotMap omega0 ⁻¹' (quotMap omega0 '' S))
  suffices quotMap omega0 ⁻¹' (quotMap omega0 '' S) =
      ⋃ p : (Fin 2 → ℤ) × (Fin 2 → ℤ), (fun z => z - periodVec omega0 p.1 p.2) ⁻¹' S by
    rw [this]; exact isOpen_iUnion fun p => hS.preimage (continuous_id.sub continuous_const)
  ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, quotMap_eq_iff]
  constructor
  · rintro ⟨w, hw, m, n, hmn⟩
    refine ⟨(-m, -n), ?_⟩
    have : z - periodVec omega0 (-m) (-n) = w := by
      have hp : periodVec omega0 (-m) (-n) = -periodVec omega0 m n := periodVec_neg m n
      rw [hp, sub_neg_eq_add]; linear_combination -hmn
    rwa [this]
  · rintro ⟨⟨m, n⟩, hw⟩
    exact ⟨z - periodVec omega0 m n, hw, -m, -n, by
      have hp : periodVec omega0 (-m) (-n) = -periodVec omega0 m n := periodVec_neg m n
      rw [hp]; abel⟩

private lemma small_set_inj {S : Set (Fin 2 → ℂ)} {z0 : Fin 2 → ℂ} {r : ℝ}
    (hr : r ≤ 1 / 4) (hsub : S ⊆ Metric.ball z0 r) {w₁ w₂ : Fin 2 → ℂ}
    (h1 : w₁ ∈ S) (h2 : w₂ ∈ S) (hq : quotMap omega0 w₁ = quotMap omega0 w₂) :
    w₁ = w₂ := by
  by_contra hne
  obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff w₁ w₂).mp hq
  have hge : (1 : ℝ) / 2 ≤ ‖w₁ - w₂‖ :=
    periodLattice_norm_ge ⟨m, n, hmn⟩ (sub_ne_zero.mpr hne)
  have hlt1 : ‖w₁ - z0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub h1
  have hlt2 : ‖w₂ - z0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub h2
  have hlt : ‖w₁ - w₂‖ < 2 * r := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - z0) - (w₂ - z0)‖ := by congr 1; abel
      _ ≤ ‖w₁ - z0‖ + ‖w₂ - z0‖ := norm_sub_le _ _
      _ < r + r := add_lt_add hlt1 hlt2
      _ = 2 * r := by ring
  linarith

private noncomputable def smallOpen {S : Set (Fin 2 → ℂ)} (hS : IsOpen S) :
    TopologicalSpace.Opens (AbelianSurface omega0) :=
  ⟨quotMap omega0 '' S, isOpen_quotMap_image hS⟩

private lemma exists_lift_section {S : Set (Fin 2 → ℂ)} (hS : IsOpen S)
    {z0 : Fin 2 → ℂ} {r : ℝ} (hr : r ≤ 1 / 4) (hsub : S ⊆ Metric.ball z0 r)
    (a : Fin 2 → ℂ) (k : ℕ) {g : (Fin 2 → ℂ) → ℂ} (hg : DifferentiableOn ℂ g S) :
    ∃ s : preimageSet omega0 (smallOpen hS) → ℂ,
      IsHolomorphicOnPreimage omega0 (smallOpen hS) s ∧
      (∀ (m n : Fin 2 → ℤ) (z : preimageSet omega0 (smallOpen hS)),
        s ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 (smallOpen hS) m n z⟩ =
          thetaFactor omega0 n (z.1 + a) ^ k * s z) ∧
      (∀ w (hw : w ∈ S), s ⟨w, ⟨w, hw, rfl⟩⟩ = g w) := by
  have hdecomp : ∀ z : preimageSet omega0 (smallOpen hS),
      ∃ w m n, w ∈ S ∧ z.1 = w + periodVec omega0 m n := by
    intro z
    rcases z.2 with ⟨w, hw, hqw⟩
    obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 w).mp hqw.symm
    exact ⟨w, m, n, hw, eq_add_of_sub_eq' hmn⟩
  have huniq : ∀ {w₁ w₂ : Fin 2 → ℂ} {m₁ n₁ m₂ n₂ : Fin 2 → ℤ},
      w₁ ∈ S → w₂ ∈ S → w₁ + periodVec omega0 m₁ n₁ = w₂ + periodVec omega0 m₂ n₂ →
      w₁ = w₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
    intro w₁ w₂ m₁ n₁ m₂ n₂ hw1 hw2 heq
    have hq : quotMap omega0 w₁ = quotMap omega0 w₂ := by
      rw [quotMap_eq_iff]
      refine ⟨m₂ - m₁, n₂ - n₁, ?_⟩
      rw [sub_eq_add_neg m₂, sub_eq_add_neg n₂, periodVec_add, periodVec_neg]
      calc w₁ - w₂ = (w₁ + periodVec omega0 m₁ n₁) - w₂ - periodVec omega0 m₁ n₁ := by abel
        _ = (w₂ + periodVec omega0 m₂ n₂) - w₂ - periodVec omega0 m₁ n₁ := by rw [heq]
        _ = periodVec omega0 m₂ n₂ + -periodVec omega0 m₁ n₁ := by abel
    have hw : w₁ = w₂ := small_set_inj hr hsub hw1 hw2 hq
    subst hw
    exact ⟨rfl, periodVec_inj (add_left_cancel heq)⟩
  set s : preimageSet omega0 (smallOpen hS) → ℂ := fun z =>
    let w := Classical.choose (hdecomp z)
    let m := Classical.choose (Classical.choose_spec (hdecomp z))
    let n := Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp z)))
    thetaFactor omega0 n (w + a) ^ k * g w
  have hs_eval : ∀ (z : preimageSet omega0 (smallOpen hS)) (w : Fin 2 → ℂ) (m n : Fin 2 → ℤ),
      w ∈ S → z.1 = w + periodVec omega0 m n →
      s z = thetaFactor omega0 n (w + a) ^ k * g w := by
    intro z w m n hw hz
    have hspec := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hdecomp z)))
    rcases huniq hspec.1 hw (hspec.2.symm.trans hz) with ⟨hw', _, hn'⟩
    exact congr_arg₂ (fun u v => thetaFactor omega0 v (u + a) ^ k * g u) hw' hn'
  refine ⟨s, ?_, ?_, ?_⟩
  · classical
    set gExt : (Fin 2 → ℂ) → ℂ := fun u =>
      if hu : u ∈ preimageSet omega0 (smallOpen hS) then s ⟨u, hu⟩ else 0
    refine ⟨gExt, fun u hu => ?_, fun z => by simp [gExt, z.2]⟩
    rcases hdecomp ⟨u, hu⟩ with ⟨w, m, n, hw, hu_eq⟩
    set T : Set (Fin 2 → ℂ) := (fun v => v - periodVec omega0 m n) ⁻¹' S
    have hT_open : IsOpen T := hS.preimage (continuous_id.sub continuous_const)
    have hu_eq' : u = w + periodVec omega0 m n := hu_eq
    have huT : u ∈ T := by
      change u - periodVec omega0 m n ∈ S; rw [hu_eq', add_sub_cancel_right]; exact hw
    set loc : (Fin 2 → ℂ) → ℂ := fun v =>
      thetaFactor omega0 n (v - periodVec omega0 m n + a) ^ k * g (v - periodVec omega0 m n)
    have hloc_diff : DifferentiableAt ℂ loc u := by
      have hsub_d : DifferentiableAt ℂ (fun v => v - periodVec omega0 m n) u :=
        differentiableAt_id.sub (differentiableAt_const _)
      refine DifferentiableAt.mul
        (((thetaFactor_differentiable omega0 n _).comp u
          (hsub_d.add (differentiableAt_const a))).pow k)
        ((hg.differentiableAt (hS.mem_nhds huT)).comp u hsub_d)
    refine (hloc_diff.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hT_open.mem_nhds huT] with v hv
    have hv_pre : v ∈ preimageSet omega0 (smallOpen hS) :=
      ⟨v - periodVec omega0 m n, hv, (quotMap_eq_iff _ _).mpr ⟨-m, -n, by
        rw [periodVec_neg]; abel⟩⟩
    simp only [gExt, dif_pos hv_pre, loc]
    exact hs_eval ⟨v, hv_pre⟩ (v - periodVec omega0 m n) m n hv (sub_add_cancel _ _).symm
  · intro m n z
    rcases hdecomp z with ⟨w, m₀, n₀, hw, hz⟩
    have hz' : z.1 + periodVec omega0 m n = w + periodVec omega0 (m₀ + m) (n₀ + n) := by
      rw [hz, periodVec_add]; abel
    rw [hs_eval _ w (m₀ + m) (n₀ + n) hw hz', hs_eval z w m₀ n₀ hw hz]
    have hcoc := thetaFactor_cocycle omega0_isSymm m₀ n₀ m n (w + a)
    have hwa : w + a + periodVec omega0 m₀ n₀ = z.1 + a := by rw [hz]; abel
    rw [hcoc, hwa, mul_pow, mul_assoc]
  · intro w hw
    have hp0 : periodVec omega0 0 0 = 0 := periodVec_zero
    rw [hs_eval ⟨w, ⟨w, hw, rfl⟩⟩ w 0 0 hw (by rw [hp0, add_zero]), thetaFactor_zero,
      one_pow, one_mul]

private lemma holo_seg_integral {ε r : ℝ} (hr0 : 0 < r) (hrε : r < ε)
    {g : (Fin 2 → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 ε)) :
    ∃ k₂ : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ k₂ (Metric.ball 0 r) ∧
      ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) r, g u - g ![u 0, 0] = u 1 * k₂ u := by
  have hε : 0 < ε := lt_trans hr0 hrε
  set ρ : ℝ := (r + ε) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρε : ρ < ε := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := lt_trans hr0 hrρ
  have hpair_mem : ∀ {z w : ℂ}, ‖z‖ < ε → ‖w‖ < ε →
      (![z, w] : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) ε := by
    intro z w hz hw
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro i; fin_cases i <;> simpa using ‹_›
  have hslice : ∀ {z : ℂ}, ‖z‖ < ε →
      DifferentiableOn ℂ (fun w : ℂ => g ![z, w]) (Metric.ball 0 ε) := by
    intro z hz w hw
    have hc : DifferentiableAt ℂ (fun t : ℂ => (![z, t] : Fin 2 → ℂ)) w :=
      differentiableAt_pi.mpr fun i => by
        fin_cases i; exact differentiableAt_const z; exact differentiableAt_id
    exact ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hpair_mem hz (by simpa using hw)))).comp w hc).differentiableWithinAt
  have hslice0 : ∀ {w : ℂ}, ‖w‖ < ε →
      DifferentiableOn ℂ (fun z : ℂ => g ![z, w]) (Metric.ball 0 ε) := by
    intro w hw z hz
    have hc : DifferentiableAt ℂ (fun t : ℂ => (![t, w] : Fin 2 → ℂ)) z :=
      differentiableAt_pi.mpr fun i => by
        fin_cases i; exact differentiableAt_id; exact differentiableAt_const w
    exact ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hpair_mem (by simpa using hz) hw))).comp z hc).differentiableWithinAt
  set ζ : ℝ → ℂ := circleMap 0 ρ
  have hζ_norm : ∀ θ : ℝ, ‖ζ θ‖ = ρ := fun θ => by
    simp [ζ, norm_circleMap_zero, abs_of_pos hρ0]
  have hζ_ne : ∀ θ : ℝ, ζ θ ≠ 0 := fun θ h0 => by
    have := hζ_norm θ; rw [h0, norm_zero] at this; linarith
  have hζ_sub_ne : ∀ {w : ℂ} (θ : ℝ), ‖w‖ < ρ → ζ θ - w ≠ 0 := by
    intro w θ hw h0
    have := hζ_norm θ; rw [sub_eq_zero.mp h0] at this; linarith
  set F : (Fin 2 → ℂ) → ℝ → ℂ := fun u θ =>
    deriv (circleMap 0 ρ) θ * ((ζ θ * (ζ θ - u 1))⁻¹ * g ![u 0, ζ θ])
  set k₂ : (Fin 2 → ℂ) → ℂ := fun u =>
    (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F u θ
  refine ⟨k₂, ?_, ?_⟩
  · set ρ₁ : ℝ := (ρ + ε) / 2
    have hρρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith
    have hρ₁ε : ρ₁ < ε := by dsimp [ρ₁]; linarith
    have hρ₁0 : 0 < ρ₁ := lt_trans hρ0 hρρ₁
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v ∈ Metric.closedBall (0 : Fin 2 → ℂ) ρ₁, ‖g v‖ ≤ M :=
      (isCompact_closedBall (0 : Fin 2 → ℂ) ρ₁).exists_bound_of_continuousOn
        (hg.continuousOn.mono (Metric.closedBall_subset_ball hρ₁ε))
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ₁0.le))
    set δ : ℝ := (ρ₁ - ρ) / 2
    have hδ0 : 0 < δ := by dsimp [δ]; linarith
    have hρδ : ρ + δ < ρ₁ := by dsimp [δ]; linarith
    have hderiv_bd : ∀ {z : ℂ} (θ : ℝ), ‖z‖ ≤ ρ →
        ‖deriv (fun t : ℂ => g ![t, ζ θ]) z‖ ≤ M / δ := by
      intro z θ hz
      have hsub : Metric.closedBall z δ ⊆ Metric.ball (0 : ℂ) ε := by
        intro t ht
        rw [Metric.mem_closedBall, dist_eq_norm] at ht
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖t‖ ≤ ‖z‖ + δ := by
          calc ‖t‖ = ‖(t - z) + z‖ := by ring_nf
            _ ≤ ‖t - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ δ + ‖z‖ := by linarith
            _ = ‖z‖ + δ := add_comm _ _
        linarith
      have hdc : DiffContOnCl ℂ (fun t : ℂ => g ![t, ζ θ]) (Metric.ball z δ) :=
        ((hslice0 (by rw [hζ_norm θ]; exact hρε)).mono
          (le_trans Metric.closure_ball_subset_closedBall hsub)).diffContOnCl
      refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ0 hdc fun t ht => hM _ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at ht
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ₁0.le]
      intro i; fin_cases i
      · dsimp
        have : ‖t‖ ≤ ‖z‖ + δ := by
          calc ‖t‖ = ‖(t - z) + z‖ := by ring_nf
            _ ≤ ‖t - z‖ + ‖z‖ := norm_add_le _ _
            _ = ‖z‖ + δ := by rw [ht, add_comm]
        linarith
      · dsimp; rw [hζ_norm θ]; exact hρρ₁.le
    set L0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
    set L1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
    set F' : (Fin 2 → ℂ) → ℝ → ((Fin 2 → ℂ) →L[ℂ] ℂ) := fun u θ =>
      (deriv (circleMap 0 ρ) θ * ((ζ θ * (ζ θ - u 1))⁻¹ *
        deriv (fun t : ℂ => g ![t, ζ θ]) (u 0))) • L0 +
      (deriv (circleMap 0 ρ) θ * ((ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹ * g ![u 0, ζ θ])) • L1
    have hhas : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ρ, ∀ θ : ℝ,
        HasFDerivAt (fun v => F v θ) (F' u θ) u := by
      intro u hu θ
      have hu0 : ‖u 0‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm u 0) (by simpa using hu)
      have hu1 : ‖u 1‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm u 1) (by simpa using hu)
      have hsub_ne : ζ θ - u 1 ≠ 0 := hζ_sub_ne θ hu1
      have hζ_lt : ‖ζ θ‖ < ε := by rw [hζ_norm θ]; exact hρε
      have hd_g : HasFDerivAt (fun v : Fin 2 → ℂ => g ![v 0, ζ θ])
          (deriv (fun t : ℂ => g ![t, ζ θ]) (u 0) • L0) u := by
        have hmem0 : u 0 ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu0 hρε
        have h1 := ((hslice0 hζ_lt).differentiableAt
          (Metric.isOpen_ball.mem_nhds hmem0)).hasDerivAt
        refine (h1.comp_hasFDerivAt u L0.hasFDerivAt).congr_fderiv ?_
        ext h; simp
      have hd_inv : HasFDerivAt (fun v : Fin 2 → ℂ => (ζ θ * (ζ θ - v 1))⁻¹)
          (((ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹) • L1) u := by
        have hsub : HasFDerivAt (fun v : Fin 2 → ℂ => ζ θ - v 1) (-L1) u :=
          ((hasFDerivAt_const (ζ θ) u).sub L1.hasFDerivAt).congr_fderiv (zero_sub L1)
        have h1 : HasFDerivAt (fun v : Fin 2 → ℂ => (ζ θ - v 1)⁻¹)
            (((ζ θ - u 1) ^ 2)⁻¹ • L1) u := by
          refine ((hasDerivAt_inv hsub_ne).comp_hasFDerivAt u hsub).congr_fderiv ?_
          ext h; simp
        have h2 := h1.const_mul (ζ θ)⁻¹
        refine (h2.congr_of_eventuallyEq
          (Eventually.of_forall fun v => by rw [mul_inv])).congr_fderiv ?_
        ext h; simp [mul_assoc]
      refine ((hd_inv.mul hd_g).const_mul (deriv (circleMap 0 ρ) θ)).congr_fderiv ?_
      ext h; simp only [F', add_apply, smul_apply, smul_eq_mul]; ring
    set η : ℝ := (ρ - r) / 2
    have hη0 : 0 < η := by dsimp [η]; linarith
    have hrη_lt : r + η < ρ := by dsimp [η]; linarith
    set B : ℝ := ρ * ((ρ * η)⁻¹ * (M / δ) + ρ⁻¹ * (η ^ 2)⁻¹ * M)
    have hB0 : 0 ≤ B := by positivity
    intro u₀ hu₀
    have hcont_F : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ρ, Continuous (fun θ : ℝ => F u θ) := by
      intro u hu
      have hu0 : ‖u 0‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm u 0) (by simpa using hu)
      have hu1 : ‖u 1‖ < ρ := lt_of_le_of_lt (norm_le_pi_norm u 1) (by simpa using hu)
      have hcd : Continuous (deriv (circleMap 0 ρ)) := by
        rw [show deriv (circleMap 0 ρ) = fun θ : ℝ => circleMap 0 ρ θ * I from
          funext fun θ => deriv_circleMap 0 ρ θ]
        exact (continuous_circleMap 0 ρ).mul continuous_const
      have hcg : Continuous (fun θ : ℝ => g ![u 0, ζ θ]) :=
        hg.continuousOn.comp_continuous
          (continuous_pi fun i => by
            fin_cases i; exact continuous_const; exact continuous_circleMap 0 ρ)
          (fun θ => hpair_mem (lt_trans hu0 hρε) (by rw [hζ_norm θ]; exact hρε))
      have hci : Continuous (fun θ : ℝ => (ζ θ * (ζ θ - u 1))⁻¹) :=
        ((continuous_circleMap 0 ρ).mul ((continuous_circleMap 0 ρ).sub continuous_const)).inv₀
          fun θ => mul_ne_zero (hζ_ne θ) (hζ_sub_ne θ hu1)
      exact hcd.mul (hci.mul hcg)
    have hball_u₀ : Metric.ball (0 : Fin 2 → ℂ) (r + η) ∈ 𝓝 u₀ :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hu₀)
    have hL0_le : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun h => by simpa [L0] using norm_le_pi_norm h 0
    have hL1_le : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun h => by simpa [L1] using norm_le_pi_norm h 1
    have hbound : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) (r + η), ∀ θ : ℝ, ‖F' u θ‖ ≤ B := by
      intro u hu θ
      have hu0 : ‖u 0‖ < r + η := lt_of_le_of_lt (norm_le_pi_norm u 0) (by simpa using hu)
      have hu1 : ‖u 1‖ < r + η := lt_of_le_of_lt (norm_le_pi_norm u 1) (by simpa using hu)
      have hsub_ge : η ≤ ‖ζ θ - u 1‖ := by
        have h1 : ‖ζ θ‖ - ‖u 1‖ ≤ ‖ζ θ - u 1‖ := norm_sub_norm_le _ _
        rw [hζ_norm θ] at h1; dsimp [η] at hu1 ⊢; linarith
      have hd_norm : ‖deriv (circleMap 0 ρ) θ‖ = ρ := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]; exact hζ_norm θ
      have hg_le : ‖g ![u 0, ζ θ]‖ ≤ M := hM _ (by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ₁0.le]
        intro i; fin_cases i
        · dsimp; linarith
        · dsimp; rw [hζ_norm θ]; linarith)
      have hder_le : ‖deriv (fun t : ℂ => g ![t, ζ θ]) (u 0)‖ ≤ M / δ :=
        hderiv_bd θ (le_of_lt (lt_trans hu0 hrη_lt))
      have hi1 : ‖(ζ θ * (ζ θ - u 1))⁻¹‖ ≤ (ρ * η)⁻¹ := by
        rw [norm_inv, norm_mul, hζ_norm θ]
        exact inv_anti₀ (mul_pos hρ0 hη0) (mul_le_mul_of_nonneg_left hsub_ge hρ0.le)
      have hi2 : ‖(ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹‖ ≤ ρ⁻¹ * (η ^ 2)⁻¹ := by
        rw [norm_mul, norm_inv, norm_inv, norm_pow, hζ_norm θ]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (sq_pos_of_pos hη0) (pow_le_pow_left₀ hη0.le hsub_ge 2))
          (inv_nonneg.mpr hρ0.le)
      have ht1 : ‖(deriv (circleMap 0 ρ) θ * ((ζ θ * (ζ θ - u 1))⁻¹ *
          deriv (fun t : ℂ => g ![t, ζ θ]) (u 0))) • L0‖ ≤ ρ * ((ρ * η)⁻¹ * (M / δ)) := by
        rw [norm_smul, norm_mul, norm_mul, hd_norm]
        calc ρ * (‖(ζ θ * (ζ θ - u 1))⁻¹‖ * ‖deriv (fun t => g ![t, ζ θ]) (u 0)‖) * ‖L0‖
            ≤ ρ * (‖(ζ θ * (ζ θ - u 1))⁻¹‖ * ‖deriv (fun t => g ![t, ζ θ]) (u 0)‖) * 1 :=
              mul_le_mul_of_nonneg_left hL0_le (by positivity)
          _ = ρ * (‖(ζ θ * (ζ θ - u 1))⁻¹‖ * ‖deriv (fun t => g ![t, ζ θ]) (u 0)‖) := mul_one _
          _ ≤ ρ * ((ρ * η)⁻¹ * (M / δ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hi1 hder_le (norm_nonneg _) (by positivity)) hρ0.le
      have ht2 : ‖(deriv (circleMap 0 ρ) θ * ((ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹ *
          g ![u 0, ζ θ])) • L1‖ ≤ ρ * (ρ⁻¹ * (η ^ 2)⁻¹ * M) := by
        rw [norm_smul, norm_mul, norm_mul, hd_norm]
        calc ρ * (‖(ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹‖ * ‖g ![u 0, ζ θ]‖) * ‖L1‖
            ≤ ρ * (‖(ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹‖ * ‖g ![u 0, ζ θ]‖) * 1 :=
              mul_le_mul_of_nonneg_left hL1_le (by positivity)
          _ = ρ * (‖(ζ θ)⁻¹ * ((ζ θ - u 1) ^ 2)⁻¹‖ * ‖g ![u 0, ζ θ]‖) := mul_one _
          _ ≤ ρ * (ρ⁻¹ * (η ^ 2)⁻¹ * M) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hi2 hg_le (norm_nonneg _) (by positivity)) hρ0.le
      calc ‖F' u θ‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ ρ * ((ρ * η)⁻¹ * (M / δ)) + ρ * (ρ⁻¹ * (η ^ 2)⁻¹ * M) := add_le_add ht1 ht2
        _ = B := by dsimp [B]; ring
    have hlip : ∀ θ : ℝ, LipschitzOnWith (Real.nnabs B) (fun u => F u θ)
        (Metric.ball 0 (r + η)) := by
      intro θ
      refine (convex_ball (0 : Fin 2 → ℂ) (r + η)).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun u hu => (hhas u (Metric.ball_subset_ball hrη_lt.le hu) θ).differentiableAt)
        (fun u hu => ?_)
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hB0,
        (hhas u (Metric.ball_subset_ball hrη_lt.le hu) θ).fderiv]
      exact hbound u hu θ
    have hmeas_F' : MeasureTheory.AEStronglyMeasurable (F' u₀)
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
      have hu0 : ‖u₀ 0‖ < ρ :=
        lt_of_le_of_lt (norm_le_pi_norm u₀ 0) (lt_trans (by simpa using hu₀) hrρ)
      have hu1 : ‖u₀ 1‖ < ρ :=
        lt_of_le_of_lt (norm_le_pi_norm u₀ 1) (lt_trans (by simpa using hu₀) hrρ)
      have hcd : Continuous (deriv (circleMap 0 ρ)) := by
        rw [show deriv (circleMap 0 ρ) = fun θ : ℝ => circleMap 0 ρ θ * I from
          funext fun θ => deriv_circleMap 0 ρ θ]
        exact (continuous_circleMap 0 ρ).mul continuous_const
      have hcg : Continuous (fun θ : ℝ => g ![u₀ 0, ζ θ]) :=
        hg.continuousOn.comp_continuous
          (continuous_pi fun i => by
            fin_cases i; exact continuous_const; exact continuous_circleMap 0 ρ)
          (fun θ => hpair_mem (lt_trans hu0 hρε) (by rw [hζ_norm θ]; exact hρε))
      have hci1 : Continuous (fun θ : ℝ => (ζ θ * (ζ θ - u₀ 1))⁻¹) :=
        ((continuous_circleMap 0 ρ).mul ((continuous_circleMap 0 ρ).sub continuous_const)).inv₀
          fun θ => mul_ne_zero (hζ_ne θ) (hζ_sub_ne θ hu1)
      have hci2 : Continuous (fun θ : ℝ => (ζ θ)⁻¹ * ((ζ θ - u₀ 1) ^ 2)⁻¹) :=
        ((continuous_circleMap 0 ρ).inv₀ hζ_ne).mul
          ((((continuous_circleMap 0 ρ).sub continuous_const).pow 2).inv₀
            fun θ => pow_ne_zero 2 (hζ_sub_ne θ hu1))
      set a : ℝ := (ρ - ‖u₀ 0‖) / 2
      have ha0 : 0 < a := by dsimp [a]; linarith
      set step : ℕ → ℂ := fun n => ((a / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hder_meas : MeasureTheory.AEStronglyMeasurable
          (fun θ : ℝ => deriv (fun t : ℂ => g ![t, ζ θ]) (u₀ 0))
          (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
        set dseq : ℕ → ℝ → ℂ := fun n θ =>
          (step n)⁻¹ * (g ![u₀ 0 + step n, ζ θ] - g ![u₀ 0, ζ θ])
        have hcont_n : ∀ n : ℕ, Continuous (dseq n) := by
          intro n
          have hsn : ‖step n‖ ≤ a := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            simp only [step, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : 0 ≤ a / ((n : ℝ) + 1))]
            exact div_le_self ha0.le hn1
          have hu_sh : ‖u₀ 0 + step n‖ < ε := by
            have := norm_add_le (u₀ 0) (step n); dsimp [a] at hsn; linarith
          have hc1 : Continuous (fun θ : ℝ => g ![u₀ 0 + step n, ζ θ]) :=
            hg.continuousOn.comp_continuous
              (continuous_pi fun i => by
                fin_cases i; exact continuous_const; exact continuous_circleMap 0 ρ)
              (fun θ => hpair_mem hu_sh (by rw [hζ_norm θ]; exact hρε))
          exact continuous_const.mul (hc1.sub hcg)
        have htend : ∀ θ : ℝ, Tendsto (fun n => dseq n θ) atTop
            (𝓝 (deriv (fun t : ℂ => g ![t, ζ θ]) (u₀ 0))) := by
          intro θ
          have hmem0 : u₀ 0 ∈ Metric.ball (0 : ℂ) ε := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu0 hρε
          have hζ_lt : ‖ζ θ‖ < ε := by rw [hζ_norm θ]; exact hρε
          have hd := ((hslice0 hζ_lt).differentiableAt
            (Metric.isOpen_ball.mem_nhds hmem0)).hasDerivAt
          have hst : Tendsto step atTop (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun n =>
              Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos ha0 (by positivity)))⟩
            have hreal : Tendsto (fun n : ℕ => a * (1 / ((n : ℝ) + 1))) atTop (𝓝 (a * 0)) :=
              tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
            rw [mul_zero] at hreal
            exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr
              fun n => by simp [step, div_eq_mul_inv]
          exact (hd.tendsto_slope_zero.comp hst).congr fun n => by
            simp [dseq, smul_eq_mul]
        exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun n => (hcont_n n).aestronglyMeasurable) (Eventually.of_forall htend)
      exact (hcd.aestronglyMeasurable.mul
          (hci1.aestronglyMeasurable.mul hder_meas)).smul_const L0 |>.add
        ((hcd.mul (hci2.mul hcg)).aestronglyMeasurable.smul_const L1)
    have hint := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
      (s := Metric.ball (0 : Fin 2 → ℂ) (r + η)) (bound := fun _ => B)
      hball_u₀
      (Filter.eventually_of_mem hball_u₀ fun u hu =>
        (hcont_F u (Metric.ball_subset_ball hrη_lt.le hu)).aestronglyMeasurable)
      ((hcont_F u₀ (Metric.ball_subset_ball hrρ.le hu₀)).intervalIntegrable 0 (2 * Real.pi))
      hmeas_F'
      (Eventually.of_forall fun θ _ => hlip θ)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ => hhas u₀ (Metric.ball_subset_ball hrρ.le hu₀) θ)
    exact (hint.2.const_mul (2 * (Real.pi : ℂ) * I)⁻¹).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : ‖u 0‖ < r := lt_of_le_of_lt (norm_le_pi_norm u 0) (by simpa using hu)
    have hu1 : ‖u 1‖ < r := lt_of_le_of_lt (norm_le_pi_norm u 1) (by simpa using hu)
    have hdc : DiffContOnCl ℂ (fun w : ℂ => g ![u 0, w]) (Metric.ball 0 ρ) :=
      ((hslice (lt_trans hu0 hrε)).mono
        (le_trans Metric.closure_ball_subset_closedBall
          (Metric.closedBall_subset_ball hρε))).diffContOnCl
    have hc1 := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu1 hrρ : u 1 ∈ Metric.ball 0 ρ)
    have hc0 := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ0)
    have hgu : g ![u 0, u 1] = g u := congr_arg g (funext fun i => by fin_cases i <;> rfl)
    rw [hgu] at hc1
    simp only [sub_zero, smul_eq_mul, circleIntegral] at hc1 hc0
    have hcd : Continuous (deriv (circleMap 0 ρ)) := by
      rw [show deriv (circleMap 0 ρ) = fun θ : ℝ => circleMap 0 ρ θ * I from
        funext fun θ => deriv_circleMap 0 ρ θ]
      exact (continuous_circleMap 0 ρ).mul continuous_const
    have hcg : Continuous (fun θ : ℝ => g ![u 0, ζ θ]) :=
      hg.continuousOn.comp_continuous
        (continuous_pi fun i => by
          fin_cases i; exact continuous_const; exact continuous_circleMap 0 ρ)
        (fun θ => hpair_mem (lt_trans hu0 hrε) (by rw [hζ_norm θ]; exact hρε))
    have hci1 : IntervalIntegrable (fun θ : ℝ => deriv (circleMap 0 ρ) θ *
        ((ζ θ - u 1)⁻¹ * g ![u 0, ζ θ])) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcd.mul ((((continuous_circleMap 0 ρ).sub continuous_const).inv₀
        fun θ => hζ_sub_ne θ (lt_trans hu1 hrρ)).mul hcg)).intervalIntegrable 0 (2 * Real.pi)
    have hci0 : IntervalIntegrable (fun θ : ℝ => deriv (circleMap 0 ρ) θ *
        ((ζ θ)⁻¹ * g ![u 0, ζ θ])) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcd.mul (((continuous_circleMap 0 ρ).inv₀ hζ_ne).mul hcg)).intervalIntegrable 0 (2 * Real.pi)
    have halg : ∀ θ : ℝ, u 1 * F u θ =
        deriv (circleMap 0 ρ) θ * ((ζ θ - u 1)⁻¹ * g ![u 0, ζ θ]) -
        deriv (circleMap 0 ρ) θ * ((ζ θ)⁻¹ * g ![u 0, ζ θ]) := by
      intro θ
      have h1 := hζ_ne θ
      have h2 := hζ_sub_ne θ (lt_trans hu1 hrρ)
      dsimp only [F]; field_simp; ring
    calc g u - g ![u 0, 0]
        = (2 * (Real.pi : ℂ) * I)⁻¹ *
            ((∫ θ in (0 : ℝ)..2 * Real.pi,
                deriv (circleMap 0 ρ) θ * ((ζ θ - u 1)⁻¹ * g ![u 0, ζ θ])) -
             (∫ θ in (0 : ℝ)..2 * Real.pi,
                deriv (circleMap 0 ρ) θ * ((ζ θ)⁻¹ * g ![u 0, ζ θ]))) := by
          rw [← hc1, ← hc0, mul_sub]
      _ = (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u 1 * F u θ := by
          rw [← intervalIntegral.integral_sub hci1 hci0]
          congr 1; exact intervalIntegral.integral_congr fun θ _ => (halg θ).symm
      _ = u 1 * k₂ u := by
          rw [intervalIntegral.integral_const_mul]; dsimp only [k₂]; ring

private lemma holo_div_zero {ε r : ℝ} (hr0 : 0 < r) (hrε : r < ε)
    {g : (Fin 2 → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 ε)) (hg0 : g 0 = 0) :
    ∃ k₁ k₂ : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ k₁ (Metric.ball 0 r) ∧
      DifferentiableOn ℂ k₂ (Metric.ball 0 r) ∧
      ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) r, g u = u 0 * k₁ u + u 1 * k₂ u := by
  have hε : 0 < ε := lt_trans hr0 hrε
  obtain ⟨k₂, hk₂_diff, hk₂_eq⟩ := holo_seg_integral hr0 hrε hg
  set g1 : ℂ → ℂ := fun w => g ![w, 0]
  have hg1_diff : DifferentiableOn ℂ g1 (Metric.ball 0 ε) := by
    intro w hw
    have hmem : (![w, 0] : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro i; fin_cases i
      · simpa using hw
      · simp [hε]
    have hc : DifferentiableAt ℂ (fun t : ℂ => (![t, 0] : Fin 2 → ℂ)) w :=
      differentiableAt_pi.mpr fun i => by
        fin_cases i; exact differentiableAt_id; exact differentiableAt_const 0
    exact ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp w hc)
      |>.differentiableWithinAt
  have hdsl : DifferentiableOn ℂ (dslope g1 0) (Metric.ball 0 ε) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))).mpr hg1_diff
  set k₁ : (Fin 2 → ℂ) → ℂ := fun u => dslope g1 0 (u 0)
  have hk₁_diff : DifferentiableOn ℂ k₁ (Metric.ball 0 r) := by
    intro u hu
    have hu0 : u 0 ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm u 0) (lt_trans (by simpa using hu) hrε)
    exact ((hdsl.differentiableAt (Metric.isOpen_ball.mem_nhds hu0)).comp u
      (differentiableAt_pi.mp differentiableAt_id 0)).differentiableWithinAt
  refine ⟨k₁, k₂, hk₁_diff, hk₂_diff, fun u hu => ?_⟩
  have h1 : u 0 * k₁ u = g ![u 0, 0] := by
    have := sub_smul_dslope g1 0 (u 0)
    have hg10 : g1 0 = 0 := by
      have h0eq : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := funext fun i => by fin_cases i <;> rfl
      change g ![0, 0] = 0; rwa [h0eq]
    rw [sub_zero, smul_eq_mul, hg10, sub_zero] at this
    exact this
  have h2 := hk₂_eq u hu
  rw [← h1] at h2
  linear_combination h2

private lemma holo_koszul_exact {ε r : ℝ} (hr0 : 0 < r) (hrε : r < ε)
    {g₁ g₂ : (Fin 2 → ℂ) → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 ε))
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball 0 ε))
    (hrel : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε, -u 1 * g₁ u + u 0 * g₂ u = 0) :
    ∃ f : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 r) ∧
      ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) r, g₁ u = u 0 * f u ∧ g₂ u = u 1 * f u := by
  have hε : 0 < ε := lt_trans hr0 hrε
  obtain ⟨f, hf_diff, hf_eq⟩ := holo_seg_integral hr0 hrε hg₂
  have hg₂_axis : ∀ w : ℂ, ‖w‖ < r → g₂ ![w, 0] = 0 := by
    intro w hw
    have hmem : ∀ z : ℂ, ‖z‖ < r → (![z, 0] : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) ε := by
      intro z hz; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [lt_trans hz hrε, hε]
    by_cases hw0 : w = 0
    · subst hw0
      have hcont : ContinuousAt (fun z : ℂ => g₂ ![z, 0]) 0 := by
        have hc : Continuous (fun z : ℂ => (![z, 0] : Fin 2 → ℂ)) :=
          continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop
        exact ContinuousAt.comp (g := g₂) (f := fun z : ℂ => (![z, 0] : Fin 2 → ℂ))
          (hg₂.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (hmem 0 (by rwa [norm_zero]))))
          hc.continuousAt
      have hseq : Tendsto (fun n : ℕ => ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => r * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (r * 0)) :=
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1))
        rw [mul_zero] at h1
        have h0c : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
          simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0)
        refine h0c.comp ?_
        refine h1.congr fun n => ?_; push_cast; ring
      have hev : ∀ n : ℕ, g₂ ![((r / ((n : ℝ) + 2) : ℝ) : ℂ), 0] = 0 := by
        intro n
        set z : ℂ := ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
        have hzr : ‖z‖ < r := by
          have hnn : (0 : ℝ) ≤ r / ((n : ℝ) + 2) := by positivity
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          exact div_lt_self hr0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hzne : z ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
        have hr' := hrel ![z, 0] (hmem z hzr)
        simp at hr'; exact hr'.resolve_left hzne
      exact tendsto_nhds_unique (hcont.tendsto.comp hseq)
        (tendsto_const_nhds.congr fun n => (hev n).symm)
    · have hr' := hrel ![w, 0] (hmem w hw)
      simp at hr'; exact hr'.resolve_left hw0
  refine ⟨f, hf_diff, fun u hu => ?_⟩
  have hu0r : ‖u 0‖ < r := lt_of_le_of_lt (norm_le_pi_norm u 0) (by simpa using hu)
  have hg2u : g₂ u = u 1 * f u := by
    have h := hf_eq u hu; rw [hg₂_axis (u 0) hu0r, sub_zero] at h; exact h
  refine ⟨?_, hg2u⟩
  have h1eq : ∀ v ∈ Metric.ball (0 : Fin 2 → ℂ) r, v 1 ≠ 0 → g₁ v = v 0 * f v := by
    intro v hv hv1
    have hv0r : ‖v 0‖ < r := lt_of_le_of_lt (norm_le_pi_norm v 0) (by simpa using hv)
    have hg2v : g₂ v = v 1 * f v := by
      have h := hf_eq v hv; rw [hg₂_axis (v 0) hv0r, sub_zero] at h; exact h
    have hr' := hrel v (Metric.ball_subset_ball hrε.le hv)
    rw [hg2v] at hr'
    apply mul_left_cancel₀ hv1; linear_combination -hr'
  by_cases hu1 : u 1 = 0
  · set δ : ℝ := r - ‖u 0‖
    have hδ : 0 < δ := sub_pos.mpr hu0r
    have hmem : ∀ t : ℂ, ‖t‖ < min r δ → (![u 0, t] : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) r := by
      intro t ht; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr0]
      intro i; fin_cases i
      · exact hu0r
      · exact lt_of_lt_of_le ht (min_le_left _ _)
    have hu_eq : (![u 0, 0] : Fin 2 → ℂ) = u := by ext i; fin_cases i <;> simp [hu1]
    set m : ℝ := min r δ
    have hm : 0 < m := lt_min hr0 hδ
    have hseq : Tendsto (fun n : ℕ => (![u 0, ((m / ((n : ℝ) + 2) : ℝ) : ℂ)] : Fin 2 → ℂ))
        atTop (𝓝 u) := by
      rw [← hu_eq, tendsto_pi_nhds]
      intro i; fin_cases i
      · exact tendsto_const_nhds
      · have h1 : Tendsto (fun n : ℕ => m * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (m * 0)) :=
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1))
        rw [mul_zero] at h1
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (h1.congr fun n => by push_cast; ring)).trans (by simp)
    have hcg1 : ContinuousAt g₁ u :=
      hg₁.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrε.le hu))
    have hcf : ContinuousAt (fun v : Fin 2 → ℂ => v 0 * f v) u :=
      (continuousAt_pi.mp continuousAt_id 0).mul
        (hf_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hu))
    refine tendsto_nhds_unique (hcg1.tendsto.comp hseq) ((hcf.tendsto.comp hseq).congr fun n => ?_)
    set t : ℂ := ((m / ((n : ℝ) + 2) : ℝ) : ℂ)
    have htm : ‖t‖ < m := by
      have hnn : (0 : ℝ) ≤ m / ((n : ℝ) + 2) := by positivity
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact div_lt_self hm (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (h1eq ![u 0, t] (hmem t htm)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity)))).symm
  · exact h1eq u hu hu1

/-! ### Section 5: The reduced length-2 subscheme `Z = {[p₀], [-p₀]}` -/

private def isSuppZ (x : AbelianSurface omega0) : Prop :=
  x = quotMap omega0 p0 ∨ x = quotMap omega0 (-p0)

private lemma isOpen_ne_quot (q : Fin 2 → ℂ) :
    IsOpen ({quotMap omega0 q}ᶜ : Set (AbelianSurface omega0)) := by
  change IsOpen (quotMap omega0 ⁻¹' {quotMap omega0 q}ᶜ)
  rw [Metric.isOpen_iff]
  intro z hz
  have hzq : quotMap omega0 z ≠ quotMap omega0 q := hz
  by_cases hex : ∃ m n : Fin 2 → ℤ, q + periodVec omega0 m n ∈ Metric.ball z (1 / 4)
  · rcases hex with ⟨m, n, hmn⟩
    set d : ℝ := ‖z - (q + periodVec omega0 m n)‖
    have hd : 0 < d := norm_pos_iff.mpr fun heq =>
      hzq ((quotMap_eq_iff z q).mpr ⟨m, n, by linear_combination sub_eq_zero.mp heq⟩)
    refine ⟨min d (1 / 4), lt_min hd (by norm_num), fun w hw hwa => ?_⟩
    obtain ⟨m', n', hmn'⟩ := (quotMap_eq_iff w q).mp hwa
    have hw_eq : w = q + periodVec omega0 m' n' := eq_add_of_sub_eq' hmn'
    have hw_ball : w ∈ Metric.ball z (1 / 4) :=
      Metric.ball_subset_ball (min_le_right _ _) hw
    have heq := small_set_inj (z0 := z) (r := 1 / 4) le_rfl (fun _ h => h) hw_ball hmn
      (by rw [hw_eq, quotMap_eq_iff]; refine ⟨m' - m, n' - n, ?_⟩
          rw [sub_eq_add_neg m', sub_eq_add_neg n', periodVec_add, periodVec_neg]; abel)
    have hlt : ‖w - z‖ < d := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hw) (min_le_left _ _)
    rw [heq, norm_sub_rev] at hlt
    exact lt_irrefl d hlt
  · push Not at hex
    refine ⟨1 / 4, by norm_num, fun w hw hwa => ?_⟩
    obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff w q).mp hwa
    exact hex m n (by rwa [← eq_add_of_sub_eq' hmn])

private noncomputable def idealZ (U : TopologicalSpace.Opens (AbelianSurface omega0)) :
    Ideal (structureRing omega0 U) where
  carrier := {f | ∀ z : preimageSet omega0 U, isSuppZ (quotMap omega0 z.1) → f.1 z = 0}
  add_mem' := fun ha hb z hz => by simp [ha z hz, hb z hz]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {f} hf z hz => by simp [hf z hz]

private lemma mem_stalkIdealOf_idealZ (x : AbelianSurface omega0) (γ : stalkRing omega0 x) :
    γ ∈ stalkIdealOf omega0 idealZ x ↔
      ∃ (U : TopologicalSpace.Opens (AbelianSurface omega0)) (hx : x ∈ U)
        (f : structureRing omega0 U), f ∈ idealZ U ∧ toStalk omega0 U x hx f = γ := by
  set J : Ideal (stalkRing omega0 x) :=
    { carrier := {γ | ∃ (U : TopologicalSpace.Opens (AbelianSurface omega0)) (hx : x ∈ U)
        (f : structureRing omega0 U), f ∈ idealZ U ∧ toStalk omega0 U x hx f = γ}
      zero_mem' := ⟨⊤, trivial, 0, (idealZ ⊤).zero_mem, map_zero _⟩
      add_mem' := fun {a b} ha' hb' => by
        rcases ha' with ⟨U₁, hx₁, f₁, hf₁, ha⟩
        rcases hb' with ⟨U₂, hx₂, f₂, hf₂, hb⟩
        exact
        ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩,
          resRing omega0 inf_le_left f₁ + resRing omega0 inf_le_right f₂,
          (idealZ _).add_mem (fun z hz => hf₁ ⟨z.1, z.2.1⟩ hz)
            (fun z hz => hf₂ ⟨z.1, z.2.2⟩ hz), by
          have hx12 : x ∈ U₁ ⊓ U₂ := ⟨hx₁, hx₂⟩
          rw [map_add, ← ha, ← hb]; congr 1
          · exact Subtype.ext (toGerm_resRing omega0 inf_le_left x hx12 f₁)
          · exact Subtype.ext (toGerm_resRing omega0 inf_le_right x hx12 f₂)⟩
      smul_mem' := fun c {a} ⟨U₁, hx₁, f₁, hf₁, ha⟩ => by
        rcases c.2 with ⟨U₂, hx₂, g, hg⟩
        refine ⟨U₂ ⊓ U₁, ⟨hx₂, hx₁⟩,
          resRing omega0 inf_le_left g * resRing omega0 inf_le_right f₁,
          (idealZ _).mul_mem_left _ (fun z hz => hf₁ ⟨z.1, z.2.2⟩ hz), ?_⟩
        change toStalk omega0 (U₂ ⊓ U₁) x ⟨hx₂, hx₁⟩ _ = c * a
        rw [map_mul, ← ha]
        congr 1
        · apply Subtype.ext
          exact (toGerm_resRing omega0 inf_le_left x ⟨hx₂, hx₁⟩ g).trans hg
        · apply Subtype.ext
          exact toGerm_resRing omega0 inf_le_right x ⟨hx₂, hx₁⟩ f₁ }
  suffices stalkIdealOf omega0 idealZ x = J by rw [this]; rfl
  apply le_antisymm
  · unfold stalkIdealOf
    refine iSup_le fun U => iSup_le fun hx => Ideal.map_le_iff_le_comap.mpr fun f hf =>
      ⟨U, hx, f, hf, rfl⟩
  · rintro γ ⟨U, hx, f, hf, rfl⟩
    unfold stalkIdealOf
    exact Ideal.mem_iSup_of_mem U (Ideal.mem_iSup_of_mem hx (Ideal.mem_map_of_mem _ hf))

private lemma toStalk_resRing_eq {U V : TopologicalSpace.Opens (AbelianSurface omega0)}
    (h : V ≤ U) (x : AbelianSurface omega0) (hx : x ∈ V) (f : structureRing omega0 U) :
    toStalk omega0 V x hx (resRing omega0 h f) = toStalk omega0 U x (h hx) f :=
  Subtype.ext (toGerm_resRing omega0 h x hx f)

private lemma toStalk_eq_of_eq_on {U₁ U₂ W : TopologicalSpace.Opens (AbelianSurface omega0)}
    (h1 : W ≤ U₁) (h2 : W ≤ U₂) (x : AbelianSurface omega0) (hx : x ∈ W)
    (f₁ : structureRing omega0 U₁) (f₂ : structureRing omega0 U₂)
    (heq : ∀ z : preimageSet omega0 W, f₁.1 ⟨z.1, h1 z.2⟩ = f₂.1 ⟨z.1, h2 z.2⟩) :
    toStalk omega0 U₁ x (h1 hx) f₁ = toStalk omega0 U₂ x (h2 hx) f₂ := by
  rw [← toStalk_resRing_eq h1 x hx f₁, ← toStalk_resRing_eq h2 x hx f₂]
  congr 1; exact Subtype.ext (funext heq)

private noncomputable def evalStalk (z0 : Fin 2 → ℂ) :
    stalkRing omega0 (quotMap omega0 z0) →+* ℂ where
  toFun γ := γ.1.liftOn (fun F => F (quotMap omega0 z0)) fun _ _ hFG => hFG.self_of_nhds
  map_one' := rfl
  map_mul' a b := by
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rfl
  map_zero' := rfl
  map_add' a b := by
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rfl

private lemma evalStalk_toStalk (z0 : Fin 2 → ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (hx : quotMap omega0 z0 ∈ U) (f : structureRing omega0 U) :
    evalStalk z0 (toStalk omega0 U (quotMap omega0 z0) hx f) = f.1 ⟨z0, hx⟩ := by
  change extendSection omega0 U f (quotMap omega0 z0) = f.1 ⟨z0, hx⟩
  exact extendSection_eq omega0 U f z0 hx

private lemma stalkRing_isUnit_of_eval_ne_zero (z0 : Fin 2 → ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (hx : quotMap omega0 z0 ∈ U) (f : structureRing omega0 U)
    (hne : f.1 ⟨z0, hx⟩ ≠ 0) :
    IsUnit (toStalk omega0 U (quotMap omega0 z0) hx f) := by
  rcases f.2.1 with ⟨g, hg, hfg⟩
  have hpre_open : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
  have hgz0 : g z0 ≠ 0 := by rw [← hfg ⟨z0, hx⟩]; exact hne
  have hcont : ContinuousAt g z0 := (hg.differentiableAt (hpre_open.mem_nhds hx)).continuousAt
  have hev : ∀ᶠ w in 𝓝 z0, w ∈ preimageSet omega0 U ∧ g w ≠ 0 :=
    Filter.inter_mem (hpre_open.mem_nhds hx) (hcont.eventually_ne hgz0)
  set V : TopologicalSpace.Opens (AbelianSurface omega0) :=
    ⟨U.1 ∩ {y | ∀ z : preimageSet omega0 U, quotMap omega0 z.1 = y → f.1 z ≠ 0}, by
      change IsOpen (quotMap omega0 ⁻¹' _)
      rw [Metric.isOpen_iff]
      intro w ⟨hwU, hwnz⟩
      have hgw : g w ≠ 0 := by rw [← hfg ⟨w, hwU⟩]; exact hwnz ⟨w, hwU⟩ rfl
      have hcw : ContinuousAt g w := (hg.differentiableAt (hpre_open.mem_nhds hwU)).continuousAt
      obtain ⟨δ, hδ, hbδ⟩ := Metric.eventually_nhds_iff_ball.mp
        (Filter.inter_mem (hpre_open.mem_nhds hwU) (hcw.eventually_ne hgw))
      refine ⟨δ, hδ, fun v hv => ⟨(hbδ v (Metric.mem_ball.mp hv)).1, fun z hz => ?_⟩⟩
      obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 v).mp hz
      have hzv : z = ⟨v + periodVec omega0 m n,
          shiftMemPreimage omega0 U m n ⟨v, (hbδ v (Metric.mem_ball.mp hv)).1⟩⟩ :=
        Subtype.ext (eq_add_of_sub_eq' hmn)
      rw [hzv, f.2.2 m n ⟨v, (hbδ v (Metric.mem_ball.mp hv)).1⟩, hfg]
      exact (hbδ v (Metric.mem_ball.mp hv)).2⟩
  have hVU : V ≤ U := fun _ hy => hy.1
  have hxV : quotMap omega0 z0 ∈ V := ⟨hx, fun z hz => by
    obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 z0).mp hz
    have hzz : z = ⟨z0 + periodVec omega0 m n, shiftMemPreimage omega0 U m n ⟨z0, hx⟩⟩ :=
      Subtype.ext (eq_add_of_sub_eq' hmn)
    rw [hzz, f.2.2 m n ⟨z0, hx⟩]; exact hne⟩
  set finv : structureRing omega0 V :=
    ⟨fun z => (f.1 ⟨z.1, hVU z.2⟩)⁻¹,
      ⟨fun w => (g w)⁻¹, fun w hw =>
        ((hg.differentiableAt (hpre_open.mem_nhds (hVU hw))).inv
          (by rw [← hfg ⟨w, hVU hw⟩]; exact hw.2 ⟨w, hVU hw⟩ rfl)).differentiableWithinAt,
        fun z => congr_arg Inv.inv (hfg ⟨z.1, hVU z.2⟩)⟩,
      fun m n z => congr_arg Inv.inv (f.2.2 m n ⟨z.1, hVU z.2⟩)⟩
  refine isUnit_iff_exists_inv.mpr ⟨toStalk omega0 V (quotMap omega0 z0) hxV finv, ?_⟩
  rw [← toStalk_resRing_eq hVU (quotMap omega0 z0) hxV f, ← map_mul]
  convert (toStalk omega0 V (quotMap omega0 z0) hxV).map_one using 2
  ext z; exact mul_inv_cancel₀ (z.2.2 ⟨z.1, hVU z.2⟩ rfl)

private lemma local_coord_generates (q q' : Fin 2 → ℂ)
    (hqq' : quotMap omega0 q ≠ quotMap omega0 q')
    (hsupp_iff : ∀ x, isSuppZ x ↔ x = quotMap omega0 q ∨ x = quotMap omega0 q') :
    ∃ (U : TopologicalSpace.Opens (AbelianSurface omega0))
      (gens : Finset (structureRing omega0 U)),
      quotMap omega0 q ∈ U ∧ (gens : Set (structureRing omega0 U)) ⊆ idealZ U ∧
      ∀ (y : AbelianSurface omega0) (hy : y ∈ U),
        stalkIdealOf omega0 idealZ y =
          Ideal.span (toStalk omega0 U y hy '' (gens : Set (structureRing omega0 U))) := by
  have hopen_ne : IsOpen (quotMap omega0 ⁻¹' ({quotMap omega0 q'}ᶜ)) :=
    (isOpen_ne_quot q').preimage continuous_quot_mk
  obtain ⟨r0, hr0, hbr0⟩ := Metric.isOpen_iff.mp hopen_ne q hqq'
  set r : ℝ := min r0 (1 / 4)
  have hr_pos : 0 < r := lt_min hr0 (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  set B : Set (Fin 2 → ℂ) := Metric.ball q r
  set U : TopologicalSpace.Opens (AbelianSurface omega0) := smallOpen (S := B) Metric.isOpen_ball
  have hqU : quotMap omega0 q ∈ U := ⟨q, Metric.mem_ball_self hr_pos, rfl⟩
  have hq'_not : quotMap omega0 q' ∉ U := by
    rintro ⟨w, hw, hqw⟩
    exact hbr0 (Metric.ball_subset_ball (min_le_left _ _) hw) hqw
  have hmk_coord : ∀ i : Fin 2, ∃ c : structureRing omega0 U,
      ∀ w (hw : w ∈ B), c.1 ⟨w, ⟨w, hw, rfl⟩⟩ = w i - q i := by
    intro i
    have hd : DifferentiableOn ℂ (fun w : Fin 2 → ℂ => w i - q i) B :=
      ((differentiable_apply i).sub (differentiable_const _)).differentiableOn
    obtain ⟨s, hholo, hper, heval⟩ :=
      exists_lift_section Metric.isOpen_ball hr_le (fun _ h => h) 0 0 hd
    exact ⟨⟨s, hholo, fun m n z => by simpa using hper m n z⟩, heval⟩
  obtain ⟨c0, hc0⟩ := hmk_coord 0
  obtain ⟨c1, hc1⟩ := hmk_coord 1
  classical
  set gens : Finset (structureRing omega0 U) := {c0, c1}
  have hc_in : ∀ c : structureRing omega0 U,
      c.1 ⟨q, hqU⟩ = 0 → c ∈ idealZ U := by
    intro c hc z hz
    rcases (hsupp_iff _).mp hz with hzq | hzq'
    · obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 q).mp hzq
      have hzeq : z = ⟨q + periodVec omega0 m n, shiftMemPreimage omega0 U m n ⟨q, hqU⟩⟩ :=
        Subtype.ext (eq_add_of_sub_eq' hmn)
      rw [hzeq, c.2.2 m n ⟨q, hqU⟩, hc]
    · exact absurd (hzq' ▸ z.2) hq'_not
  have hgens_sub : (gens : Set (structureRing omega0 U)) ⊆ idealZ U := by
    intro c hc
    simp only [gens, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with hcc | hcc
    · rw [hcc]; exact hc_in c0 (by rw [hc0 q (Metric.mem_ball_self hr_pos), sub_self])
    · rw [hcc]; exact hc_in c1 (by rw [hc1 q (Metric.mem_ball_self hr_pos), sub_self])
  refine ⟨U, gens, hqU, hgens_sub, fun y hy => ?_⟩
  apply le_antisymm
  · rw [SetLike.le_def]
    intro γ hγ
    by_cases hyq : y = quotMap omega0 q
    · subst hyq
      obtain ⟨V, hqV, f, hfZ, rfl⟩ := (mem_stalkIdealOf_idealZ _ γ).mp hγ
      rcases f.2.1 with ⟨gf, hgf, hfg⟩
      have hVopen : IsOpen (preimageSet omega0 V) := V.isOpen.preimage continuous_quot_mk
      obtain ⟨δ0, hδ0, hbδ0⟩ := Metric.isOpen_iff.mp hVopen q hqV
      set ε : ℝ := min r δ0
      have hε : 0 < ε := lt_min hr_pos hδ0
      set δ : ℝ := ε / 2
      have hδ : 0 < δ := half_pos hε
      have hδε : δ < ε := half_lt_self hε
      have hg_shift : DifferentiableOn ℂ (fun u => gf (q + u)) (Metric.ball 0 ε) := by
        intro u hu
        have hmem : q + u ∈ preimageSet omega0 V :=
          hbδ0 (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
                   have hu' : ‖u‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hu
                   exact lt_of_lt_of_le hu' (min_le_right _ _))
        exact ((hgf.differentiableAt (hVopen.mem_nhds hmem)).comp u
          ((differentiableAt_const q).add differentiableAt_id)).differentiableWithinAt
      have hg0 : gf (q + 0) = 0 := by
        rw [add_zero, ← hfg ⟨q, hqV⟩]
        exact hfZ ⟨q, hqV⟩ ((hsupp_iff _).mpr (Or.inl rfl))
      obtain ⟨k₁, k₂, hk₁, hk₂, hdiv⟩ := holo_div_zero hδ hδε hg_shift hg0
      set Bδ : Set (Fin 2 → ℂ) := Metric.ball q δ
      set W : TopologicalSpace.Opens (AbelianSurface omega0) :=
        smallOpen (S := Bδ) Metric.isOpen_ball
      have hδ_le : δ ≤ 1 / 4 := le_trans hδε.le (le_trans (min_le_left _ _) hr_le)
      have hWU : W ≤ U := Set.image_mono
        (Metric.ball_subset_ball (le_trans hδε.le (min_le_left _ _)))
      have hWV : W ≤ V := by
        rintro _ ⟨w, hw, rfl⟩
        exact hbδ0 (Metric.ball_subset_ball (le_trans hδε.le (min_le_right _ _)) hw)
      have hqW : quotMap omega0 q ∈ W := ⟨q, Metric.mem_ball_self hδ, rfl⟩
      have hmk_k : ∀ k : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ k (Metric.ball 0 δ) →
          ∃ sk : structureRing omega0 W,
            ∀ w (hw : w ∈ Bδ), sk.1 ⟨w, ⟨w, hw, rfl⟩⟩ = k (w - q) := by
        intro k hk
        have hkd : DifferentiableOn ℂ (fun w => k (w - q)) Bδ := fun w hw => by
          have hw' : w - q ∈ Metric.ball (0 : Fin 2 → ℂ) δ := by
            rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
            exact Metric.mem_ball.mp hw
          have hsub : DifferentiableAt ℂ (fun x : Fin 2 → ℂ => x - q) w :=
            differentiableAt_id.sub (differentiableAt_const q)
          exact ((hk.differentiableAt (Metric.isOpen_ball.mem_nhds hw')).comp w hsub)
            |>.differentiableWithinAt
        obtain ⟨s, hholo, hper, heval⟩ :=
          exists_lift_section Metric.isOpen_ball hδ_le (fun _ h => h) 0 0 hkd
        exact ⟨⟨s, hholo, fun m n z => by simpa using hper m n z⟩, heval⟩
      obtain ⟨sk1, hsk1⟩ := hmk_k k₁ hk₁
      obtain ⟨sk2, hsk2⟩ := hmk_k k₂ hk₂
      have hfeq : toStalk omega0 V (quotMap omega0 q) hqV f =
          toStalk omega0 W (quotMap omega0 q) hqW sk1 *
            toStalk omega0 U (quotMap omega0 q) hy c0 +
          toStalk omega0 W (quotMap omega0 q) hqW sk2 *
            toStalk omega0 U (quotMap omega0 q) hy c1 := by
        rw [← toStalk_resRing_eq hWU _ hqW c0, ← toStalk_resRing_eq hWU _ hqW c1,
          ← map_mul, ← map_mul, ← map_add]
        refine toStalk_eq_of_eq_on hWV (le_refl W) _ hqW f _ fun z => ?_
        rcases z.2 with ⟨w, hw, hqw⟩
        obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 w).mp hqw.symm
        have hzw : z.1 = w + periodVec omega0 m n := eq_add_of_sub_eq' hmn
        have hwW : w ∈ preimageSet omega0 W := ⟨w, hw, rfl⟩
        have hsub_z : z = ⟨w + periodVec omega0 m n, shiftMemPreimage omega0 W m n ⟨w, hwW⟩⟩ :=
          Subtype.ext hzw
        set rhs := sk1 * resRing omega0 hWU c0 + sk2 * resRing omega0 hWU c1
        change f.1 ⟨z.1, hWV z.2⟩ = rhs.1 z
        have hlhs : f.1 ⟨z.1, hWV z.2⟩ = f.1 ⟨w, hWV hwW⟩ := by
          have : (⟨z.1, hWV z.2⟩ : preimageSet omega0 V) =
              ⟨w + periodVec omega0 m n, shiftMemPreimage omega0 V m n ⟨w, hWV hwW⟩⟩ :=
            Subtype.ext hzw
          rw [this]; exact f.2.2 m n ⟨w, hWV hwW⟩
        rw [hlhs, hsub_z, rhs.2.2 m n ⟨w, hwW⟩]
        have hwB : w ∈ B := Metric.ball_subset_ball (le_trans hδε.le (min_le_left _ _)) hw
        have hw0 : w - q ∈ Metric.ball (0 : Fin 2 → ℂ) δ := by
          rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact Metric.mem_ball.mp hw
        have hval := hdiv (w - q) hw0
        rw [add_sub_cancel] at hval
        change f.1 ⟨w, hWV hwW⟩ =
          sk1.1 ⟨w, hwW⟩ * c0.1 ⟨w, ⟨w, hwB, rfl⟩⟩ +
            sk2.1 ⟨w, hwW⟩ * c1.1 ⟨w, ⟨w, hwB, rfl⟩⟩
        rw [hfg ⟨w, hWV hwW⟩, hval, hsk1 w hw, hsk2 w hw, hc0 w hwB, hc1 w hwB]
        simp only [Pi.sub_apply]; ring
      rw [hfeq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c0, by simp [gens], rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c1, by simp [gens], rfl⟩))
    · rcases hy with ⟨w, hw, rfl⟩
      have hwq : w ≠ q := fun h => hyq (congr_arg (quotMap omega0) h)
      have hne : w 0 - q 0 ≠ 0 ∨ w 1 - q 1 ≠ 0 := by
        by_contra hc; push Not at hc
        exact hwq (funext fun i => by fin_cases i <;> exact sub_eq_zero.mp (by simp [hc]))
      have htop : Ideal.span (toStalk omega0 U (quotMap omega0 w) ⟨w, hw, rfl⟩ ''
          (gens : Set (structureRing omega0 U))) = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        rcases hne with h0 | h1
        · have hm0 : toStalk omega0 U (quotMap omega0 w) ⟨w, hw, rfl⟩ c0 ∈
              Ideal.span (toStalk omega0 U (quotMap omega0 w) ⟨w, hw, rfl⟩ '' (gens : Set _)) :=
            Ideal.subset_span ⟨c0, by simp [gens], rfl⟩
          have hu0 := stalkRing_isUnit_of_eval_ne_zero w U ⟨w, hw, rfl⟩ c0 (by rwa [hc0 w hw])
          rw [Ideal.eq_top_of_isUnit_mem _ hm0 hu0]; trivial
        · have hm1 : toStalk omega0 U (quotMap omega0 w) ⟨w, hw, rfl⟩ c1 ∈
              Ideal.span (toStalk omega0 U (quotMap omega0 w) ⟨w, hw, rfl⟩ '' (gens : Set _)) :=
            Ideal.subset_span ⟨c1, by simp [gens], rfl⟩
          have hu1 := stalkRing_isUnit_of_eval_ne_zero w U ⟨w, hw, rfl⟩ c1 (by rwa [hc1 w hw])
          rw [Ideal.eq_top_of_isUnit_mem _ hm1 hu1]; trivial
      rw [htop]; exact Submodule.mem_top
  · rw [Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact (mem_stalkIdealOf_idealZ y _).mpr ⟨U, hy, c, hgens_sub hc, rfl⟩

private noncomputable def subschemeZ : IdealSheaf omega0 where
  ideal := idealZ
  res_mem {_ _} h {_} hf z hz := hf ⟨z.1, h z.2⟩ hz
  local_mem f hloc z hz := by
    obtain ⟨V, hVU, hxV, hfV⟩ := hloc (quotMap omega0 z.1) z.2
    exact hfV ⟨z.1, hxV⟩ hz
  coherent x := by
    by_cases hxp : x = quotMap omega0 p0
    · subst hxp
      exact local_coord_generates p0 (-p0) p0_ne_neg_p0_quot (fun _ => Iff.rfl)
    · by_cases hxn : x = quotMap omega0 (-p0)
      · subst hxn
        exact local_coord_generates (-p0) p0 p0_ne_neg_p0_quot.symm
          (fun _ => or_comm)
      · set U : TopologicalSpace.Opens (AbelianSurface omega0) :=
          ⟨{quotMap omega0 p0}ᶜ ∩ {quotMap omega0 (-p0)}ᶜ,
            (isOpen_ne_quot p0).inter (isOpen_ne_quot (-p0))⟩
        have hxU : x ∈ U := ⟨hxp, hxn⟩
        have h1in : (1 : structureRing omega0 U) ∈ idealZ U := fun z hz => by
          rcases hz with hp | hn
          · exact absurd hp z.2.1
          · exact absurd hn z.2.2
        refine ⟨U, {1}, hxU, by simpa using h1in, fun y hy => ?_⟩
        have h1mem : (1 : stalkRing omega0 y) ∈ stalkIdealOf omega0 idealZ y :=
          (mem_stalkIdealOf_idealZ y 1).mpr ⟨U, hy, 1, h1in, map_one _⟩
        rw [Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one]
        symm; rw [Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨1, Finset.mem_coe.mpr (Finset.mem_singleton_self 1), map_one _⟩

private lemma stalk_finrank_at_supp (q : Fin 2 → ℂ) (hq : isSuppZ (quotMap omega0 q)) :
    letI : Algebra ℂ (stalkRing omega0 (quotMap omega0 q)) :=
      stalkAlgebra omega0 (quotMap omega0 q)
    Module.Finite ℂ (stalkRing omega0 (quotMap omega0 q) ⧸
      stalkIdealOf omega0 subschemeZ.ideal (quotMap omega0 q)) ∧
    Module.finrank ℂ (stalkRing omega0 (quotMap omega0 q) ⧸
      stalkIdealOf omega0 subschemeZ.ideal (quotMap omega0 q)) = 1 := by
  let _ : Algebra ℂ (stalkRing omega0 (quotMap omega0 q)) :=
    stalkAlgebra omega0 (quotMap omega0 q)
  set I := stalkIdealOf omega0 subschemeZ.ideal (quotMap omega0 q)
  have hev_comm : ∀ c : ℂ, evalStalk q (algebraMap ℂ _ c) = c := fun c =>
    evalStalk_toStalk q ⊤ trivial (algebraMap ℂ (structureRing omega0 ⊤) c)
  set ev : stalkRing omega0 (quotMap omega0 q) →ₗ[ℂ] ℂ :=
    { toFun := evalStalk q
      map_add' := map_add (evalStalk q)
      map_smul' := fun c γ => by
        rw [Algebra.smul_def, map_mul, hev_comm]; rfl }
  have hker : ∀ γ : stalkRing omega0 (quotMap omega0 q), γ ∈ I ↔ ev γ = 0 := by
    intro γ
    constructor
    · intro hγ
      obtain ⟨U, hxU, f, hf, rfl⟩ := (mem_stalkIdealOf_idealZ _ γ).mp hγ
      show evalStalk q (toStalk omega0 U (quotMap omega0 q) hxU f) = 0
      rw [evalStalk_toStalk]; exact hf ⟨q, hxU⟩ hq
    · intro h0
      rcases γ.2 with ⟨U, hxU, f, hf⟩
      have hγ_eq : toStalk omega0 U (quotMap omega0 q) hxU f = γ := Subtype.ext hf
      have hfq : f.1 ⟨q, hxU⟩ = 0 := by
        rw [← evalStalk_toStalk q U hxU f, hγ_eq]; exact h0
      have hother : ∃ q' : Fin 2 → ℂ, quotMap omega0 q ≠ quotMap omega0 q' ∧
          ∀ x, isSuppZ x ↔ x = quotMap omega0 q ∨ x = quotMap omega0 q' := by
        rcases hq with hp | hn
        · exact ⟨-p0, hp ▸ p0_ne_neg_p0_quot, fun x => by simp [isSuppZ, hp]⟩
        · exact ⟨p0, hn ▸ p0_ne_neg_p0_quot.symm, fun x => by simp [isSuppZ, hn, or_comm]⟩
      rcases hother with ⟨q', hqq', hiff⟩
      set V : TopologicalSpace.Opens (AbelianSurface omega0) :=
        ⟨U.1 ∩ {quotMap omega0 q'}ᶜ, U.isOpen.inter (isOpen_ne_quot q')⟩
      have hVU : V ≤ U := fun _ hy => hy.1
      have hqV : quotMap omega0 q ∈ V := ⟨hxU, hqq'⟩
      have hres_mem : resRing omega0 hVU f ∈ idealZ V := by
        intro z hz
        rcases (hiff _).mp hz with hzq | hzq'
        · obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 q).mp hzq
          have hzeq : (⟨z.1, hVU z.2⟩ : preimageSet omega0 U) =
              ⟨q + periodVec omega0 m n, shiftMemPreimage omega0 U m n ⟨q, hxU⟩⟩ :=
            Subtype.ext (eq_add_of_sub_eq' hmn)
          change f.1 ⟨z.1, hVU z.2⟩ = 0
          rw [hzeq, f.2.2 m n ⟨q, hxU⟩, hfq]
        · exact absurd hzq' z.2.2
      exact (mem_stalkIdealOf_idealZ _ γ).mpr
        ⟨V, hqV, resRing omega0 hVU f, hres_mem,
          (toStalk_resRing_eq hVU _ hqV f).trans hγ_eq⟩
  have hle : I.restrictScalars ℂ ≤ LinearMap.ker ev := fun γ hγ => (hker γ).mp hγ
  have hsurj : Function.Surjective ev := fun c =>
    ⟨algebraMap ℂ _ c, hev_comm c⟩
  have hinj : Function.Injective ((I.restrictScalars ℂ).liftQ ev hle) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((hker γ).mpr hx)
  have hbij : Function.Bijective ((I.restrictScalars ℂ).liftQ ev hle) :=
    ⟨hinj, fun c => let ⟨γ, hγ⟩ := hsurj c; ⟨Submodule.Quotient.mk γ, hγ⟩⟩
  set e : (stalkRing omega0 (quotMap omega0 q) ⧸ I) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofBijective ((I.restrictScalars ℂ).liftQ ev hle) hbij
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self]⟩

private lemma subschemeZ_isZeroDimLengthTwo : IsZeroDimLengthTwo omega0 subschemeZ := by
  classical
  set S : Finset (AbelianSurface omega0) := {quotMap omega0 p0, quotMap omega0 (-p0)}
  refine ⟨S, fun x => ?_, fun x hx => ?_, ?_⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton]
    change isSuppZ x ↔ stalkIdealOf omega0 idealZ x ≠ ⊤
    constructor
    · rintro (rfl | rfl) htop
      · have h1 : (1 : stalkRing omega0 (quotMap omega0 p0)) ∈ stalkIdealOf omega0 idealZ _ := by
          rw [htop]; trivial
        obtain ⟨U, hxU, f, hf, hfeq⟩ := (mem_stalkIdealOf_idealZ _ 1).mp h1
        have := congr_arg (evalStalk p0) hfeq
        rw [evalStalk_toStalk, map_one, hf ⟨p0, hxU⟩ (Or.inl rfl)] at this
        exact zero_ne_one this
      · have h1 : (1 : stalkRing omega0 (quotMap omega0 (-p0))) ∈ stalkIdealOf omega0 idealZ _ := by
          rw [htop]; trivial
        obtain ⟨U, hxU, f, hf, hfeq⟩ := (mem_stalkIdealOf_idealZ _ 1).mp h1
        have := congr_arg (evalStalk (-p0)) hfeq
        rw [evalStalk_toStalk, map_one, hf ⟨-p0, hxU⟩ (Or.inr rfl)] at this
        exact zero_ne_one this
    · intro hne
      by_contra hns
      simp only [isSuppZ, not_or] at hns
      set U : TopologicalSpace.Opens (AbelianSurface omega0) :=
        ⟨{quotMap omega0 p0}ᶜ ∩ {quotMap omega0 (-p0)}ᶜ,
          (isOpen_ne_quot p0).inter (isOpen_ne_quot (-p0))⟩
      have h1in : (1 : structureRing omega0 U) ∈ idealZ U := fun z hz =>
        hz.elim (fun h => absurd h z.2.1) (fun h => absurd h z.2.2)
      have h1mem : (1 : stalkRing omega0 x) ∈ stalkIdealOf omega0 idealZ x :=
        (mem_stalkIdealOf_idealZ x 1).mpr ⟨U, hns, 1, h1in, map_one _⟩
      exact hne (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (stalk_finrank_at_supp p0 (Or.inl rfl)).1
    · exact (stalk_finrank_at_supp (-p0) (Or.inr rfl)).1
  · rw [Finset.sum_pair p0_ne_neg_p0_quot,
      (stalk_finrank_at_supp p0 (Or.inl rfl)).2,
      (stalk_finrank_at_supp (-p0) (Or.inr rfl)).2]

/-! ### Section 6: Decomposable rank-2 bundle `E = O_A(Θ₁) ⊕ O_A(Θ₂)` and Koszul extension -/

private def IsShiftedTheta (a : Fin 2 → ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (s : preimageSet omega0 U → ℂ) : Prop :=
  IsHolomorphicOnPreimage omega0 U s ∧
    ∀ (m n : Fin 2 → ℤ) (z : preimageSet omega0 U),
      s ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 U m n z⟩ =
        thetaFactor omega0 n (z.1 + a) * s z

private noncomputable def shiftedThetaSubmod (a : Fin 2 → ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface omega0)) :
    Submodule (structureRing omega0 U) (preimageSet omega0 U → ℂ) where
  carrier := {s | IsShiftedTheta a U s}
  zero_mem' := ⟨⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩, fun _ _ _ => by simp⟩
  add_mem' := fun {s₁ s₂} h1 h2 =>
    ⟨let ⟨g₁, hg₁, he₁⟩ := h1.1; let ⟨g₂, hg₂, he₂⟩ := h2.1
     ⟨g₁ + g₂, hg₁.add hg₂, fun z => by simp [he₁ z, he₂ z]⟩,
     fun m n z => by simp [h1.2 m n z, h2.2 m n z, mul_add]⟩
  smul_mem' := fun f {s} hs =>
    ⟨let ⟨gf, hgf, hef⟩ := f.2.1; let ⟨gs, hgs, hes⟩ := hs.1
     ⟨gf * gs, hgf.mul hgs, fun z => congr_arg₂ (· * ·) (hef z) (hes z)⟩,
     fun m n z => by
       show f.1 _ * s _ = thetaFactor omega0 n (z.1 + a) * (f.1 z * s z)
       rw [f.2.2 m n z, hs.2 m n z]; ring⟩

private noncomputable def resShifted (a : Fin 2 → ℂ)
    {U V : TopologicalSpace.Opens (AbelianSurface omega0)} (h : V ≤ U)
    (s : shiftedThetaSubmod a U) : shiftedThetaSubmod a V :=
  ⟨fun z => s.1 ⟨z.1, h z.2⟩,
    let ⟨g, hg, he⟩ := s.2.1
    ⟨g, hg.mono (Set.preimage_mono h), fun z => he ⟨z.1, h z.2⟩⟩,
    fun m n z => s.2.2 m n ⟨z.1, h z.2⟩⟩

private lemma glue_shifted (a : Fin 2 → ℂ)
    {U : TopologicalSpace.Opens (AbelianSurface omega0)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface omega0)) (hle : ∀ i, cover i ≤ U)
    (hcov : (U : Set (AbelianSurface omega0)) ⊆ ⋃ i, (cover i : Set (AbelianSurface omega0)))
    (sf : ∀ i, shiftedThetaSubmod a (cover i))
    (hcompat : ∀ i j, resShifted a (@inf_le_left _ _ (cover i) (cover j)) (sf i) =
      resShifted a (@inf_le_right _ _ (cover i) (cover j)) (sf j)) :
    ∃ s : shiftedThetaSubmod a U, ∀ i, resShifted a (hle i) s = sf i := by
  have hcomp : ∀ i j (z : preimageSet omega0 (cover i ⊓ cover j)),
      (sf i).1 ⟨z.1, z.2.1⟩ = (sf j).1 ⟨z.1, z.2.2⟩ :=
    fun i j z => congr_fun (congr_arg Subtype.val (hcompat i j)) z
  refine ⟨⟨gluedPreimageFun omega0 cover hcov (fun i => (sf i).1),
    gluedPreimageFun_holo omega0 cover hle hcov (fun i => (sf i).1)
      (fun i => (sf i).2.1) hcomp,
    fun m n z => ?_⟩,
    fun i => Subtype.ext (funext fun z =>
      gluedPreimageFun_eq omega0 cover hcov (fun j => (sf j).1) hcomp hle i z)⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov z.2)
  rw [gluedPreimageFun_eq omega0 cover hcov (fun j => (sf j).1) hcomp hle i
      ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 (cover i) m n ⟨z.1, hi⟩⟩,
    (sf i).2.2 m n ⟨z.1, hi⟩,
    gluedPreimageFun_eq omega0 cover hcov (fun j => (sf j).1) hcomp hle i ⟨z.1, hi⟩]

private noncomputable def bundleE : OModuleSheaf omega0 where
  sec U := shiftedThetaSubmod yShift U × shiftedThetaSubmod (-yShift) U
  instAdd _ := inferInstance
  instMod _ := inferInstance
  res h p := (resShifted yShift h p.1, resShifted (-yShift) h p.2)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  res_add _ _ _ := rfl
  res_smul _ _ _ := rfl
  locality _ hle hcov s t hst := Prod.ext
    (Subtype.ext (funext fun z => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov z.2)
      exact congr_fun (congr_arg (fun p => p.1.1) (hst i)) ⟨z.1, hi⟩))
    (Subtype.ext (funext fun z => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov z.2)
      exact congr_fun (congr_arg (fun p => p.2.1) (hst i)) ⟨z.1, hi⟩))
  gluing cover hle hcov sf hcompat := by
    obtain ⟨s₁, hs₁⟩ := glue_shifted yShift cover hle hcov (fun i => (sf i).1)
      (fun i j => congr_arg Prod.fst (hcompat i j))
    obtain ⟨s₂, hs₂⟩ := glue_shifted (-yShift) cover hle hcov (fun i => (sf i).2)
      (fun i j => congr_arg Prod.snd (hcompat i j))
    exact ⟨(s₁, s₂), fun i => Prod.ext (hs₁ i) (hs₂ i)⟩

private lemma exists_local_frame (z0 : Fin 2 → ℂ) (a : Fin 2 → ℂ) (k : ℕ) :
    let U := smallOpen (S := Metric.ball z0 (1 / 4)) Metric.isOpen_ball
    ∃ e : preimageSet omega0 U → ℂ,
      IsHolomorphicOnPreimage omega0 U e ∧
      (∀ (m n : Fin 2 → ℤ) (z : preimageSet omega0 U),
        e ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 U m n z⟩ =
          thetaFactor omega0 n (z.1 + a) ^ k * e z) ∧
      (∀ z : preimageSet omega0 U, e z ≠ 0) ∧
      (∀ w (hw : w ∈ Metric.ball z0 (1 / 4)), e ⟨w, ⟨w, hw, rfl⟩⟩ = 1) := by
  intro U
  obtain ⟨e, hholo, hper, heval⟩ := exists_lift_section
    (S := Metric.ball z0 (1 / 4)) Metric.isOpen_ball le_rfl (fun _ h => h) a k
    (differentiableOn_const (1 : ℂ))
  refine ⟨e, hholo, hper, fun z => ?_, heval⟩
  rcases z.2 with ⟨w, hw, hqw⟩
  obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 w).mp hqw.symm
  have hzeq : z = ⟨w + periodVec omega0 m n,
      shiftMemPreimage omega0 U m n ⟨w, ⟨w, hw, rfl⟩⟩⟩ :=
    Subtype.ext (eq_add_of_sub_eq' hmn)
  rw [hzeq, hper m n ⟨w, ⟨w, hw, rfl⟩⟩, heval w hw, mul_one]
  exact pow_ne_zero k (thetaFactor_ne_zero omega0 n _)

private lemma div_by_frame_holo {U V : TopologicalSpace.Opens (AbelianSurface omega0)}
    (hVU : V ≤ U) {s : preimageSet omega0 V → ℂ} (hs : IsHolomorphicOnPreimage omega0 V s)
    {e : preimageSet omega0 U → ℂ} (he : IsHolomorphicOnPreimage omega0 U e)
    (henz : ∀ z : preimageSet omega0 U, e z ≠ 0) :
    IsHolomorphicOnPreimage omega0 V (fun z => s z / e ⟨z.1, hVU z.2⟩) := by
  rcases hs with ⟨gs, hgs, hes⟩
  rcases he with ⟨ge, hge, hee⟩
  refine ⟨fun w => gs w / ge w, fun w hw => ?_, fun z => by simp [hes z, hee ⟨z.1, hVU z.2⟩]⟩
  have hopenV : IsOpen (preimageSet omega0 V) := V.isOpen.preimage continuous_quot_mk
  have hopenU : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
  have hge_ne : ge w ≠ 0 := by rw [← hee ⟨w, hVU hw⟩]; exact henz ⟨w, hVU hw⟩
  have hd : DifferentiableAt ℂ (fun v => gs v * (ge v)⁻¹) w :=
    (hgs.differentiableAt (hopenV.mem_nhds hw)).mul
      ((hge.differentiableAt (hopenU.mem_nhds (hVU hw))).inv hge_ne)
  simpa only [div_eq_mul_inv] using hd.differentiableWithinAt

private lemma bundleE_isLocallyFreeRankTwo : IsLocallyFreeRankTwo omega0 bundleE := by
  intro x
  obtain ⟨z0, rfl⟩ := Quotient.exists_rep x
  set U := smallOpen (S := Metric.ball z0 (1 / 4)) Metric.isOpen_ball
  obtain ⟨e₁, he₁_holo, he₁_per, he₁_nz, _⟩ := exists_local_frame z0 yShift 1
  obtain ⟨e₂, he₂_holo, he₂_per, he₂_nz, _⟩ := exists_local_frame z0 (-yShift) 1
  let hdiv : ∀ (a : Fin 2 → ℂ) (e : preimageSet omega0 U → ℂ),
      IsHolomorphicOnPreimage omega0 U e →
      (∀ (m n : Fin 2 → ℤ) (z : preimageSet omega0 U),
        e ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 U m n z⟩ =
          thetaFactor omega0 n (z.1 + a) ^ 1 * e z) →
      (∀ z : preimageSet omega0 U, e z ≠ 0) →
      ∀ (V : TopologicalSpace.Opens (AbelianSurface omega0)) (hV : V ≤ U),
        shiftedThetaSubmod a V ≃ structureRing omega0 V :=
    fun a e heh hep hen V hV =>
      { toFun := fun s => ⟨fun z => s.1 z / e ⟨z.1, hV z.2⟩,
          div_by_frame_holo hV s.2.1 heh hen, fun m n z => by
            dsimp only; rw [s.2.2 m n z, hep m n ⟨z.1, hV z.2⟩, pow_one,
              mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _)]⟩
        invFun := fun f => ⟨fun z => f.1 z * e ⟨z.1, hV z.2⟩,
          let ⟨gf, hgf, hef⟩ := f.2.1; let ⟨ge, hge, hee⟩ := heh
          ⟨gf * ge, hgf.mul (hge.mono (Set.preimage_mono hV)),
            fun z => by simp [hef z, hee ⟨z.1, hV z.2⟩]⟩,
          fun m n z => by
            dsimp only; rw [f.2.2 m n z, hep m n ⟨z.1, hV z.2⟩, pow_one]; ring⟩
        left_inv := fun s => Subtype.ext (funext fun z => div_mul_cancel₀ _ (hen ⟨z.1, hV z.2⟩))
        right_inv := fun f => Subtype.ext (funext fun z => mul_div_cancel_right₀ _ (hen ⟨z.1, hV z.2⟩)) }
  refine ⟨U, fun V hV => (hdiv yShift e₁ he₁_holo he₁_per he₁_nz V hV).prodCongr
      (hdiv (-yShift) e₂ he₂_holo he₂_per he₂_nz V hV),
    ⟨z0, Metric.mem_ball_self (by norm_num), rfl⟩, ?_, ?_, ?_⟩
  · intro V hV s t
    apply Prod.ext <;> apply Subtype.ext <;> funext z
    · exact add_div (s.1.1 z) (t.1.1 z) (e₁ ⟨z.1, hV z.2⟩)
    · exact add_div (s.2.1 z) (t.2.1 z) (e₂ ⟨z.1, hV z.2⟩)
  · intro V hV f s
    apply Prod.ext <;> apply Subtype.ext <;> funext z
    · exact mul_div_assoc (f.1 z) (s.1.1 z) (e₁ ⟨z.1, hV z.2⟩)
    · exact mul_div_assoc (f.1 z) (s.2.1 z) (e₂ ⟨z.1, hV z.2⟩)
  · intro V W hWV hVU s
    apply Prod.ext <;> apply Subtype.ext <;> funext z <;> rfl

private lemma mem_twistedIdeal2_iff (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (s : preimageSet omega0 U → ℂ) :
    IsTwistedIdealSection omega0 2 subschemeZ U s ↔
      IsThetaSection omega0 2 U s ∧
        ∀ z : preimageSet omega0 U, isSuppZ (quotMap omega0 z.1) → s z = 0 := by
  constructor
  · rintro ⟨hth, hloc⟩
    refine ⟨hth, fun z hz => ?_⟩
    obtain ⟨V, hVU, hxV, hmem⟩ := hloc (quotMap omega0 z.1) z.2
    have hev : ∀ u ∈ Submodule.span ℂ {w : preimageSet omega0 V → ℂ |
        ∃ (f : structureRing omega0 V) (t : preimageSet omega0 V → ℂ),
          f ∈ subschemeZ.ideal V ∧ IsThetaSection omega0 2 V t ∧ w = f.1 * t},
        u ⟨z.1, hxV⟩ = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hu
      rintro _ ⟨f, t, hf, _, rfl⟩
      simp [hf ⟨z.1, hxV⟩ hz]
    exact hev _ hmem
  · rintro ⟨hth, hvan⟩
    refine ⟨hth, fun x hx => ?_⟩
    obtain ⟨z0, rfl⟩ := Quotient.exists_rep x
    set W := smallOpen (S := Metric.ball z0 (1 / 4)) Metric.isOpen_ball
    obtain ⟨e, he_holo, he_per, he_nz, _⟩ := exists_local_frame z0 0 2
    set V := U ⊓ W
    have hVU : V ≤ U := inf_le_left
    have hVW : V ≤ W := inf_le_right
    have hxV : quotMap omega0 z0 ∈ V := ⟨hx, ⟨z0, Metric.mem_ball_self (by norm_num), rfl⟩⟩
    have he_per' : ∀ (m n : Fin 2 → ℤ) (z : preimageSet omega0 W),
        e ⟨z.1 + periodVec omega0 m n, shiftMemPreimage omega0 W m n z⟩ =
          thetaFactor omega0 n z.1 ^ 2 * e z := fun m n z => by simpa using he_per m n z
    set f : structureRing omega0 V :=
      ⟨fun z => s ⟨z.1, hVU z.2⟩ / e ⟨z.1, hVW z.2⟩,
        div_by_frame_holo hVW
          (let ⟨g, hg, heq⟩ := hth.1
           ⟨g, hg.mono (Set.preimage_mono hVU), fun z => heq ⟨z.1, hVU z.2⟩⟩)
          he_holo he_nz,
        fun m n z => by
          dsimp only; rw [hth.2 m n ⟨z.1, hVU z.2⟩, he_per' m n ⟨z.1, hVW z.2⟩,
            mul_div_mul_left _ _ (pow_ne_zero 2 (thetaFactor_ne_zero omega0 n _))]⟩
    have hfZ : f ∈ subschemeZ.ideal V := fun z hz => by
      change s ⟨z.1, hVU z.2⟩ / e ⟨z.1, hVW z.2⟩ = 0
      rw [hvan ⟨z.1, hVU z.2⟩ hz, zero_div]
    have heV : IsThetaSection omega0 2 V (fun z => e ⟨z.1, hVW z.2⟩) :=
      ⟨let ⟨g, hg, heq⟩ := he_holo
       ⟨g, hg.mono (Set.preimage_mono hVW), fun z => heq ⟨z.1, hVW z.2⟩⟩,
       fun m n z => he_per' m n ⟨z.1, hVW z.2⟩⟩
    refine ⟨V, hVU, hxV, Submodule.subset_span ⟨f, fun z => e ⟨z.1, hVW z.2⟩, hfZ, heV, ?_⟩⟩
    ext z; exact (div_mul_cancel₀ _ (he_nz ⟨z.1, hVW z.2⟩)).symm

private noncomputable def s1Sec (U : TopologicalSpace.Opens (AbelianSurface omega0)) :
    shiftedThetaSubmod yShift U :=
  ⟨fun z => s1 z.1, ⟨s1, differentiable_s1.differentiableOn, fun _ => rfl⟩,
    fun m n z => s1_period m n z.1⟩

private noncomputable def s2Sec (U : TopologicalSpace.Opens (AbelianSurface omega0)) :
    shiftedThetaSubmod (-yShift) U :=
  ⟨fun z => s2 z.1, ⟨s2, differentiable_s2.differentiableOn, fun _ => rfl⟩,
    fun m n z => by dsimp only; rw [show z.1 + -yShift = z.1 - yShift by abel]; exact s2_period m n z.1⟩

private noncomputable def iotaApp (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (f : structureRing omega0 U) :
    shiftedThetaSubmod yShift U × shiftedThetaSubmod (-yShift) U :=
  (⟨fun z => f.1 z * s1 z.1, (shiftedThetaSubmod yShift U).smul_mem f (s1Sec U).2⟩,
   ⟨fun z => f.1 z * s2 z.1, (shiftedThetaSubmod (-yShift) U).smul_mem f (s2Sec U).2⟩)

private noncomputable def iotaHom : OModuleHom omega0 (structureSheaf omega0) bundleE where
  app U f := iotaApp U f
  map_add _ f g := Prod.ext
    (Subtype.ext (funext fun z => add_mul (f.1 z) (g.1 z) (s1 z.1)))
    (Subtype.ext (funext fun z => add_mul (f.1 z) (g.1 z) (s2 z.1)))
  map_smul _ f g := Prod.ext
    (Subtype.ext (funext fun z => mul_assoc (f.1 z) (g.1 z) (s1 z.1)))
    (Subtype.ext (funext fun z => mul_assoc (f.1 z) (g.1 z) (s2 z.1)))
  naturality _ _ := rfl

private noncomputable def piHom :
    OModuleHom omega0 bundleE (twistedIdealSheaf omega0 2 subschemeZ) where
  app U p := ⟨fun z => -s2 z.1 * p.1.1 z + s1 z.1 * p.2.1 z,
    (mem_twistedIdeal2_iff U _).mpr
      ⟨⟨let ⟨g₁, hg₁, he₁⟩ := p.1.2.1; let ⟨g₂, hg₂, he₂⟩ := p.2.2.1
        ⟨fun w => -s2 w * g₁ w + s1 w * g₂ w,
          ((differentiable_s2.neg.differentiableOn.mul hg₁).add
            (differentiable_s1.differentiableOn.mul hg₂)),
          fun z => by simp [he₁ z, he₂ z]⟩,
        fun m n z => by
          dsimp only; rw [s2_period, p.1.2.2, s1_period, p.2.2.2]
          have h2 : z.1 + -yShift = z.1 - yShift := by abel
          rw [h2]
          have hmul := thetaFactor_shift_mul n z.1
          linear_combination (-s2 z.1 * p.1.1 z + s1 z.1 * p.2.1 z) * hmul⟩,
       fun z hz => by
         rcases (s1_s2_zero_iff z.1).mpr hz with ⟨h1, h2⟩
         simp [h1, h2]⟩⟩
  map_add U p q := Subtype.ext (funext fun z => by
    change -s2 z.1 * (p.1.1 z + q.1.1 z) + s1 z.1 * (p.2.1 z + q.2.1 z) =
      (-s2 z.1 * p.1.1 z + s1 z.1 * p.2.1 z) + (-s2 z.1 * q.1.1 z + s1 z.1 * q.2.1 z); ring)
  map_smul U f p := Subtype.ext (funext fun z => by
    change -s2 z.1 * (f.1 z * p.1.1 z) + s1 z.1 * (f.1 z * p.2.1 z) =
      f.1 z * (-s2 z.1 * p.1.1 z + s1 z.1 * p.2.1 z); ring)
  naturality _ _ := rfl

private lemma s1_not_zero_on_ball (z0 : Fin 2 → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball z0 r, s1 w ≠ 0 := by
  by_contra hall; push Not at hall
  have h1 : ∀ w : Fin 2 → ℂ, s1 w = 0 := by
    intro w
    set φ : ℂ → ℂ := fun t => s1 (z0 + t • (w - z0))
    have hφd : Differentiable ℂ φ := fun t =>
      (differentiable_s1 _).comp t ((differentiableAt_const z0).add
        (differentiableAt_id.smul_const (w - z0)))
    have hφa : AnalyticOnNhd ℂ φ Set.univ := fun t _ =>
      hφd.differentiableOn.analyticAt Filter.univ_mem
    have hφc : Continuous (fun t : ℂ => z0 + t • (w - z0)) := by fun_prop
    have h0mem : z0 + (0 : ℂ) • (w - z0) ∈ Metric.ball z0 r := by
      simp [Metric.mem_ball_self hr]
    have hev : φ =ᶠ[𝓝 (0 : ℂ)] 0 := Filter.eventually_of_mem
      (hφc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0mem))
      (fun t ht => hall _ ht)
    have h1z := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev (Set.mem_univ 1)
    simpa [φ] using h1z
  obtain ⟨_, ε, ψ, _, _, hε, _, _, _, hright, _, _, _⟩ :=
    exists_local_biholo_sPair p0 (Or.inl rfl)
  set u : Fin 2 → ℂ := ![(ε / 2 : ℝ), 0]
  have hu : u ∈ Metric.ball (0 : Fin 2 → ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro i; fin_cases i
    · simp [u, abs_of_pos hε, half_lt_self hε]
    · simp [u, hε]
  have heq := congr_fun (hright u hu) 0
  simp only [sPair, Matrix.cons_val_zero, h1 (ψ u), u] at heq
  exact (Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε))) heq.symm

private def mkNonzeroOpen (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (s : (Fin 2 → ℂ) → ℂ) (hs : Differentiable ℂ s)
    (hper : ∀ (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ), s (z + periodVec omega0 m n) ≠ 0 ↔ s z ≠ 0) :
    TopologicalSpace.Opens (AbelianSurface omega0) where
  carrier := U.1 ∩ {y | ∀ w, quotMap omega0 w = y → s w ≠ 0}
  is_open' := by
    have hopenU : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
    change IsOpen (quotMap omega0 ⁻¹' _)
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, hwnz⟩
    obtain ⟨δ, hδ, hbδ⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.inter_mem (hopenU.mem_nhds hwU)
        (hs.continuous.continuousAt.eventually_ne (hwnz w rfl)))
    refine ⟨δ, hδ, fun v hv => ⟨(hbδ v (Metric.mem_ball.mp hv)).1, fun u hu => ?_⟩⟩
    obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff u v).mp hu
    rw [eq_add_of_sub_eq' hmn, hper m n v]
    exact (hbδ v (Metric.mem_ball.mp hv)).2

private lemma s1_period_nz (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    s1 (z + periodVec omega0 m n) ≠ 0 ↔ s1 z ≠ 0 := by
  rw [s1_period]; exact mul_ne_zero_iff_left (thetaFactor_ne_zero omega0 n _)

private lemma s2_period_nz (m n : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    s2 (z + periodVec omega0 m n) ≠ 0 ↔ s2 z ≠ 0 := by
  rw [s2_period]; exact mul_ne_zero_iff_left (thetaFactor_ne_zero omega0 n _)

private noncomputable def divThetaByS1 (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (g : preimageSet omega0 U → ℂ) (hg_th : IsThetaSection omega0 2 U g) :
    shiftedThetaSubmod (-yShift) (mkNonzeroOpen U s1 differentiable_s1 s1_period_nz) :=
  let V := mkNonzeroOpen U s1 differentiable_s1 s1_period_nz
  let hVU : V ≤ U := fun _ hy => hy.1
  ⟨fun z => g ⟨z.1, hVU z.2⟩ / s1 z.1,
   div_by_frame_holo (le_refl V)
     (let ⟨gg, hgg, hegg⟩ := hg_th.1
      ⟨gg, hgg.mono (Set.preimage_mono hVU), fun z => hegg ⟨z.1, hVU z.2⟩⟩)
     ⟨s1, differentiable_s1.differentiableOn, fun _ => rfl⟩ (fun z => z.2.2 z.1 rfl),
   fun m n z => by
     dsimp only
     rw [hg_th.2 m n ⟨z.1, hVU z.2⟩, s1_period m n z.1, ← thetaFactor_shift_mul n z.1,
       show z.1 + -yShift = z.1 - yShift by abel, mul_assoc,
       mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _), mul_div_assoc]⟩

private noncomputable def divThetaByS2 (U : TopologicalSpace.Opens (AbelianSurface omega0))
    (g : preimageSet omega0 U → ℂ) (hg_th : IsThetaSection omega0 2 U g) :
    shiftedThetaSubmod yShift (mkNonzeroOpen U s2 differentiable_s2 s2_period_nz) :=
  let V := mkNonzeroOpen U s2 differentiable_s2 s2_period_nz
  let hVU : V ≤ U := fun _ hy => hy.1
  ⟨fun z => -(g ⟨z.1, hVU z.2⟩ / s2 z.1),
   let ⟨gd, hgd, hegd⟩ := div_by_frame_holo (le_refl V)
     (let ⟨gg, hgg, hegg⟩ := hg_th.1
      ⟨gg, hgg.mono (Set.preimage_mono hVU), fun z => hegg ⟨z.1, hVU z.2⟩⟩)
     ⟨s2, differentiable_s2.differentiableOn, fun _ => rfl⟩ (fun z => z.2.2 z.1 rfl)
   ⟨-gd, hgd.neg, fun z => by simp [hegd z]⟩,
   fun m n z => by
     dsimp only
     rw [hg_th.2 m n ⟨z.1, hVU z.2⟩, s2_period m n z.1, ← thetaFactor_shift_mul n z.1,
       mul_comm (thetaFactor omega0 n (z.1 + yShift)) (thetaFactor omega0 n (z.1 - yShift)),
       mul_assoc, mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _),
       mul_div_assoc, mul_neg]⟩

private lemma koszul_isShortExact :
    IsShortExact omega0 (structureSheaf omega0) bundleE
      (twistedIdealSheaf omega0 2 subschemeZ) iotaHom piHom := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U (f₁ : structureRing omega0 U) (f₂ : structureRing omega0 U) heq
    apply Subtype.ext; ext z
    have hopen : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
    by_contra hne
    rcases f₁.2.1 with ⟨g₁, hg₁, he₁⟩
    rcases f₂.2.1 with ⟨g₂, hg₂, he₂⟩
    have hcd : ContinuousAt (fun w => g₁ w - g₂ w) z.1 :=
      ((hg₁.differentiableAt (hopen.mem_nhds z.2)).sub
        (hg₂.differentiableAt (hopen.mem_nhds z.2))).continuousAt
    have hnz : g₁ z.1 - g₂ z.1 ≠ 0 := by
      rw [← he₁ z, ← he₂ z]; exact sub_ne_zero.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.inter_mem (hopen.mem_nhds z.2) (hcd.eventually_ne hnz))
    obtain ⟨w, hw, hs1w⟩ := s1_not_zero_on_ball z.1 hr
    rcases hball w (Metric.mem_ball.mp hw) with ⟨hwU, hgw⟩
    have hprod := congr_fun (congr_arg (fun p => p.1.1) heq) ⟨w, hwU⟩
    change f₁.1 ⟨w, hwU⟩ * s1 w = f₂.1 ⟨w, hwU⟩ * s1 w at hprod
    rw [he₁, he₂] at hprod
    exact hgw (sub_eq_zero.mpr (mul_right_cancel₀ hs1w hprod))
  · intro U (f : structureRing omega0 U)
    apply Subtype.ext; funext z
    show -s2 z.1 * (f.1 z * s1 z.1) + s1 z.1 * (f.1 z * s2 z.1) = 0
    ring
  · intro U e hπe x hxU
    have hopenU : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
    have hrelU : ∀ z : preimageSet omega0 U, -s2 z.1 * e.1.1 z + s1 z.1 * e.2.1 z = 0 :=
      fun z => congr_fun (congr_arg Subtype.val hπe) z
    by_cases hsupp : isSuppZ x
    · obtain ⟨q, hq_cases, rfl⟩ : ∃ q : Fin 2 → ℂ, (q = p0 ∨ q = -p0) ∧ x = quotMap omega0 q := by
        rcases hsupp with rfl | rfl
        · exact ⟨p0, Or.inl rfl, rfl⟩
        · exact ⟨-p0, Or.inr rfl, rfl⟩
      obtain ⟨W₀, ε₀, ψ, hW₀_open, hqW₀, hε₀, hmaps, hψmaps, hleft, hright, _, hψ0, hψdiff⟩ :=
        exists_local_biholo_sPair q hq_cases
      set Bq := Metric.ball q (1 / 4)
      set Uf := smallOpen (S := Bq) Metric.isOpen_ball
      obtain ⟨e₁, he₁h, he₁p, he₁nz, _⟩ := exists_local_frame q yShift 1
      obtain ⟨e₂, he₂h, he₂p, he₂nz, _⟩ := exists_local_frame q (-yShift) 1
      obtain ⟨δ₀, hδ₀, hbδ₀⟩ := Metric.isOpen_iff.mp
        (hW₀_open.inter (hopenU.inter Metric.isOpen_ball)) q
        ⟨hqW₀, hxU, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)⟩
      have hψ_cont : ContinuousAt ψ 0 :=
        (hψdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))).continuousAt
      obtain ⟨ε, hε, hbε⟩ := Metric.eventually_nhds_iff_ball.mp
        (Filter.inter_mem (Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hε₀)
          (hψ_cont.preimage_mem_nhds (by rw [hψ0]; exact Metric.ball_mem_nhds q hδ₀)))
      have hψ_sub : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε,
          ψ u ∈ W₀ ∧ ψ u ∈ preimageSet omega0 U ∧ ψ u ∈ Bq := fun u hu =>
        hbδ₀ (hbε u (Metric.mem_ball.mp hu)).2
      have hdiv1 := div_by_frame_holo (U := Uf) (V := U ⊓ Uf) inf_le_right
        (resShifted yShift inf_le_left e.1).2.1 he₁h he₁nz
      have hdiv2 := div_by_frame_holo (U := Uf) (V := U ⊓ Uf) inf_le_right
        (resShifted (-yShift) inf_le_left e.2).2.1 he₂h he₂nz
      rcases hdiv1 with ⟨a₁, ha₁, hea₁⟩
      rcases hdiv2 with ⟨a₂, ha₂, hea₂⟩
      rcases he₁h with ⟨ge₁, hge₁, hee₁⟩
      rcases he₂h with ⟨ge₂, hge₂, hee₂⟩
      have hopenUUf : IsOpen (preimageSet omega0 (U ⊓ Uf)) :=
        (U ⊓ Uf).isOpen.preimage continuous_quot_mk
      have hopenUf : IsOpen (preimageSet omega0 Uf) := Uf.isOpen.preimage continuous_quot_mk
      set g₁ : (Fin 2 → ℂ) → ℂ := fun u => a₁ (ψ u) * ge₁ (ψ u)
      set g₂ : (Fin 2 → ℂ) → ℂ := fun u => a₂ (ψ u) * ge₂ (ψ u)
      have hψ_UUf : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε,
          ψ u ∈ preimageSet omega0 (U ⊓ Uf) := fun u hu =>
        ⟨(hψ_sub u hu).2.1, ⟨ψ u, (hψ_sub u hu).2.2, rfl⟩⟩
      have hg₁_d : DifferentiableOn ℂ g₁ (Metric.ball 0 ε) := fun u hu =>
        let hψd := hψdiff.differentiableAt
          (Metric.isOpen_ball.mem_nhds (hbε u (Metric.mem_ball.mp hu)).1)
        (((ha₁.differentiableAt (hopenUUf.mem_nhds (hψ_UUf u hu))).comp u hψd).mul
          ((hge₁.differentiableAt (hopenUf.mem_nhds (hψ_UUf u hu).2)).comp u hψd))
          |>.differentiableWithinAt
      have hg₂_d : DifferentiableOn ℂ g₂ (Metric.ball 0 ε) := fun u hu =>
        let hψd := hψdiff.differentiableAt
          (Metric.isOpen_ball.mem_nhds (hbε u (Metric.mem_ball.mp hu)).1)
        (((ha₂.differentiableAt (hopenUUf.mem_nhds (hψ_UUf u hu))).comp u hψd).mul
          ((hge₂.differentiableAt (hopenUf.mem_nhds (hψ_UUf u hu).2)).comp u hψd))
          |>.differentiableWithinAt
      have hg₁_val : ∀ (u : Fin 2 → ℂ) (hu : u ∈ Metric.ball 0 ε),
          g₁ u = e.1.1 ⟨ψ u, (hψ_sub u hu).2.1⟩ := fun u hu => by
        have hm := hψ_UUf u hu
        simp only [g₁, ← hea₁ ⟨ψ u, hm⟩, ← hee₁ ⟨ψ u, hm.2⟩]
        exact div_mul_cancel₀ _ (he₁nz ⟨ψ u, hm.2⟩)
      have hg₂_val : ∀ (u : Fin 2 → ℂ) (hu : u ∈ Metric.ball 0 ε),
          g₂ u = e.2.1 ⟨ψ u, (hψ_sub u hu).2.1⟩ := fun u hu => by
        have hm := hψ_UUf u hu
        simp only [g₂, ← hea₂ ⟨ψ u, hm⟩, ← hee₂ ⟨ψ u, hm.2⟩]
        exact div_mul_cancel₀ _ (he₂nz ⟨ψ u, hm.2⟩)
      have hrel : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε, -u 1 * g₁ u + u 0 * g₂ u = 0 := by
        intro u hu
        have hsp := hright u (hbε u (Metric.mem_ball.mp hu)).1
        have hu0 : u 0 = s1 (ψ u) := (congr_fun hsp 0).symm
        have hu1 : u 1 = s2 (ψ u) := (congr_fun hsp 1).symm
        rw [hu0, hu1, hg₁_val u hu, hg₂_val u hu]
        exact hrelU ⟨ψ u, (hψ_sub u hu).2.1⟩
      set r : ℝ := ε / 2
      have hr0 : 0 < r := half_pos hε
      have hrε : r < ε := half_lt_self hε
      obtain ⟨fk, hfk_d, hfk_eq⟩ := holo_koszul_exact hr0 hrε hg₁_d hg₂_d hrel
      set S : Set (Fin 2 → ℂ) := Metric.ball q δ₀ ∩ sPair ⁻¹' Metric.ball 0 r
      have hS_open : IsOpen S := Metric.isOpen_ball.inter
        (Metric.isOpen_ball.preimage (continuous_pi fun i => by
          fin_cases i; exact differentiable_s1.continuous; exact differentiable_s2.continuous))
      have hqS : q ∈ S := ⟨Metric.mem_ball_self hδ₀, by
        have hspq : sPair q = 0 := by rw [← hψ0]; exact hright 0 (Metric.mem_ball_self hε₀)
        simp [hspq, hr0]⟩
      have hS_sub : S ⊆ Metric.ball q (1 / 4) := fun w hw => (hbδ₀ hw.1).2.2
      have hcomp_d : DifferentiableOn ℂ (fun w => fk (sPair w)) S := fun w hw =>
        ((hfk_d.differentiableAt (Metric.isOpen_ball.mem_nhds hw.2)).comp w
          (differentiableAt_pi.mpr fun i => by
            fin_cases i; exact differentiable_s1 w; exact differentiable_s2 w))
          |>.differentiableWithinAt
      obtain ⟨sf, hsf_h, hsf_p, hsf_ev⟩ :=
        exists_lift_section hS_open le_rfl hS_sub 0 0 hcomp_d
      have hVU : smallOpen hS_open ≤ U := by rintro _ ⟨w, hw, rfl⟩; exact (hbδ₀ hw.1).2.1
      set fsec : structureRing omega0 (smallOpen hS_open) :=
        ⟨sf, hsf_h, fun m n z => by rw [hsf_p m n z, pow_zero, one_mul]⟩
      refine ⟨smallOpen hS_open, hVU, fsec, ⟨q, hqS, rfl⟩, ?_⟩
      have hcheck : ∀ z : preimageSet omega0 (smallOpen hS_open),
          fsec.1 z * s1 z.1 = e.1.1 ⟨z.1, hVU z.2⟩ ∧
          fsec.1 z * s2 z.1 = e.2.1 ⟨z.1, hVU z.2⟩ := by
        intro z
        rcases z.2 with ⟨w, hw, hqw⟩
        obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 w).mp hqw.symm
        have hzw : z.1 = w + periodVec omega0 m n := eq_add_of_sub_eq' hmn
        have hwV : w ∈ preimageSet omega0 (smallOpen hS_open) := ⟨w, hw, rfl⟩
        have hzeq : z = ⟨w + periodVec omega0 m n,
            shiftMemPreimage omega0 (smallOpen hS_open) m n ⟨w, hwV⟩⟩ :=
          Subtype.ext hzw
        have hzeqU : (⟨z.1, hVU z.2⟩ : preimageSet omega0 U) =
            ⟨w + periodVec omega0 m n, shiftMemPreimage omega0 U m n ⟨w, hVU hwV⟩⟩ :=
          Subtype.ext hzw
        have hsp_r : sPair w ∈ Metric.ball (0 : Fin 2 → ℂ) r := hw.2
        have hsp_ε : sPair w ∈ Metric.ball (0 : Fin 2 → ℂ) ε :=
          Metric.ball_subset_ball hrε.le hsp_r
        have hψw : ψ (sPair w) = w := hleft w (hbδ₀ hw.1).1
        rcases hfk_eq (sPair w) hsp_r with ⟨hk1, hk2⟩
        have hw1 : fsec.1 ⟨w, hwV⟩ * s1 w = e.1.1 ⟨w, hVU hwV⟩ := by
          have hv := hg₁_val (sPair w) hsp_ε
          simp only [hψw] at hv
          change sf ⟨w, hwV⟩ * s1 w = _; rw [hsf_ev w hw, mul_comm]; exact hk1.symm.trans hv
        have hw2 : fsec.1 ⟨w, hwV⟩ * s2 w = e.2.1 ⟨w, hVU hwV⟩ := by
          have hv := hg₂_val (sPair w) hsp_ε
          simp only [hψw] at hv
          change sf ⟨w, hwV⟩ * s2 w = _; rw [hsf_ev w hw, mul_comm]; exact hk2.symm.trans hv
        refine ⟨?_, ?_⟩
        · have hf1 := fsec.2.2 m n ⟨w, hwV⟩
          have he1 := e.1.2.2 m n ⟨w, hVU hwV⟩
          have h1 : fsec.1 z = fsec.1 ⟨w, hwV⟩ := by rw [hzeq]; exact hf1
          have h2 : e.1.1 ⟨z.1, hVU z.2⟩ = thetaFactor omega0 n (w + yShift) * e.1.1 ⟨w, hVU hwV⟩ := by
            rw [hzeqU]; exact he1
          rw [h1, h2, hzw, s1_period, ← hw1]; ring
        · have hf2 := fsec.2.2 m n ⟨w, hwV⟩
          have he2 := e.2.2.2 m n ⟨w, hVU hwV⟩
          have h1 : fsec.1 z = fsec.1 ⟨w, hwV⟩ := by rw [hzeq]; exact hf2
          have h2 : e.2.1 ⟨z.1, hVU z.2⟩ = thetaFactor omega0 n (w - yShift) * e.2.1 ⟨w, hVU hwV⟩ := by
            rw [hzeqU]; simpa [sub_eq_add_neg] using he2
          rw [h1, h2, hzw, s2_period, ← hw2]; ring
      exact Prod.ext (Subtype.ext (funext fun z => (hcheck z).1))
        (Subtype.ext (funext fun z => (hcheck z).2))
    · obtain ⟨z0, rfl⟩ := Quotient.exists_rep x
      have hnz : s1 z0 ≠ 0 ∨ s2 z0 ≠ 0 := by
        by_contra hc; push Not at hc
        exact hsupp ((s1_s2_zero_iff z0).mp hc)
      rcases hnz with hs1_nz | hs2_nz
      · set V := mkNonzeroOpen U s1 differentiable_s1 s1_period_nz
        have hVU : V ≤ U := fun _ hy => hy.1
        have hxV : quotMap omega0 z0 ∈ V := ⟨hxU, fun u hu => by
          obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff u z0).mp hu
          rw [eq_add_of_sub_eq' hmn, s1_period]
          exact mul_ne_zero (thetaFactor_ne_zero omega0 n _) hs1_nz⟩
        set fsec : structureRing omega0 V :=
          ⟨fun z => e.1.1 ⟨z.1, hVU z.2⟩ / s1 z.1,
            div_by_frame_holo (le_refl V) (resShifted yShift hVU e.1).2.1
              ⟨s1, differentiable_s1.differentiableOn, fun _ => rfl⟩
              (fun z => z.2.2 z.1 rfl),
            fun m n z => by
              dsimp only; rw [e.1.2.2 m n ⟨z.1, hVU z.2⟩, s1_period m n z.1,
                mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _)]⟩
        refine ⟨V, hVU, fsec, hxV, Prod.ext
          (Subtype.ext (funext fun z => by
            show e.1.1 ⟨z.1, hVU z.2⟩ / s1 z.1 * s1 z.1 = e.1.1 ⟨z.1, hVU z.2⟩
            exact div_mul_cancel₀ _ (z.2.2 z.1 rfl)))
          (Subtype.ext (funext fun z => ?_))⟩
        show e.1.1 ⟨z.1, hVU z.2⟩ / s1 z.1 * s2 z.1 = e.2.1 ⟨z.1, hVU z.2⟩
        have hs1z : s1 z.1 ≠ 0 := z.2.2 z.1 rfl
        have hr := hrelU ⟨z.1, hVU z.2⟩
        field_simp [hs1z]; linear_combination -hr
      · set V := mkNonzeroOpen U s2 differentiable_s2 s2_period_nz
        have hVU : V ≤ U := fun _ hy => hy.1
        have hxV : quotMap omega0 z0 ∈ V := ⟨hxU, fun u hu => by
          obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff u z0).mp hu
          rw [eq_add_of_sub_eq' hmn, s2_period]
          exact mul_ne_zero (thetaFactor_ne_zero omega0 n _) hs2_nz⟩
        set fsec : structureRing omega0 V :=
          ⟨fun z => e.2.1 ⟨z.1, hVU z.2⟩ / s2 z.1,
            div_by_frame_holo (le_refl V) (resShifted (-yShift) hVU e.2).2.1
              ⟨s2, differentiable_s2.differentiableOn, fun _ => rfl⟩
              (fun z => z.2.2 z.1 rfl),
            fun m n z => by
              dsimp only; rw [e.2.2.2 m n ⟨z.1, hVU z.2⟩, s2_period m n z.1,
                show z.1 + -yShift = z.1 - yShift by abel,
                mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _)]⟩
        refine ⟨V, hVU, fsec, hxV, Prod.ext
          (Subtype.ext (funext fun z => ?_))
          (Subtype.ext (funext fun z => by
            show e.2.1 ⟨z.1, hVU z.2⟩ / s2 z.1 * s2 z.1 = e.2.1 ⟨z.1, hVU z.2⟩
            exact div_mul_cancel₀ _ (z.2.2 z.1 rfl)))⟩
        show e.2.1 ⟨z.1, hVU z.2⟩ / s2 z.1 * s1 z.1 = e.1.1 ⟨z.1, hVU z.2⟩
        have hs2z : s2 z.1 ≠ 0 := z.2.2 z.1 rfl
        have hr := hrelU ⟨z.1, hVU z.2⟩
        field_simp [hs2z]; linear_combination hr
  · intro U g x hxU
    have hopenU : IsOpen (preimageSet omega0 U) := U.isOpen.preimage continuous_quot_mk
    rcases (mem_twistedIdeal2_iff U g.1).mp g.2 with ⟨hg_th, hg_van⟩
    by_cases hsupp : isSuppZ x
    · obtain ⟨q, hq_cases, rfl⟩ : ∃ q : Fin 2 → ℂ, (q = p0 ∨ q = -p0) ∧ x = quotMap omega0 q := by
        rcases hsupp with rfl | rfl
        · exact ⟨p0, Or.inl rfl, rfl⟩
        · exact ⟨-p0, Or.inr rfl, rfl⟩
      obtain ⟨W₀, ε₀, ψ, hW₀_open, hqW₀, hε₀, _, _, hleft, hright, _, hψ0, hψdiff⟩ :=
        exists_local_biholo_sPair q hq_cases
      set Bq := Metric.ball q (1 / 4)
      obtain ⟨δ₀, hδ₀, hbδ₀⟩ := Metric.isOpen_iff.mp
        (hW₀_open.inter (hopenU.inter Metric.isOpen_ball)) q
        ⟨hqW₀, hxU, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)⟩
      have hψ_cont : ContinuousAt ψ 0 :=
        (hψdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀))).continuousAt
      obtain ⟨ε, hε, hbε⟩ := Metric.eventually_nhds_iff_ball.mp
        (Filter.inter_mem (Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hε₀)
          (hψ_cont.preimage_mem_nhds (by rw [hψ0]; exact Metric.ball_mem_nhds q hδ₀)))
      rcases hg_th.1 with ⟨gg, hgg, hegg⟩
      have hgg_comp : DifferentiableOn ℂ (fun u => gg (ψ u)) (Metric.ball 0 ε) := fun u hu =>
        ((hgg.differentiableAt (hopenU.mem_nhds (hbδ₀ (hbε u (Metric.mem_ball.mp hu)).2).2.1)).comp u
          (hψdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hbε u (Metric.mem_ball.mp hu)).1)))
          |>.differentiableWithinAt
      have hgg0 : gg (ψ 0) = 0 := by
        rw [hψ0, ← hegg ⟨q, hxU⟩]; exact hg_van ⟨q, hxU⟩ hsupp
      set r : ℝ := ε / 2
      have hr0 : 0 < r := half_pos hε
      have hrε : r < ε := half_lt_self hε
      obtain ⟨k₁, k₂, hk₁, hk₂, hdiv⟩ := holo_div_zero hr0 hrε hgg_comp hgg0
      set S : Set (Fin 2 → ℂ) := Metric.ball q δ₀ ∩ sPair ⁻¹' Metric.ball 0 r
      have hS_open : IsOpen S := Metric.isOpen_ball.inter
        (Metric.isOpen_ball.preimage (continuous_pi fun i => by
          fin_cases i; exact differentiable_s1.continuous; exact differentiable_s2.continuous))
      have hqS : q ∈ S := ⟨Metric.mem_ball_self hδ₀, by
        have hspq : sPair q = 0 := by rw [← hψ0]; exact hright 0 (Metric.mem_ball_self hε₀)
        simp [hspq, hr0]⟩
      have hS_sub : S ⊆ Bq := fun w hw => (hbδ₀ hw.1).2.2
      have hd1 : DifferentiableOn ℂ (fun w => -k₂ (sPair w)) S := fun w hw =>
        ((hk₂.differentiableAt (Metric.isOpen_ball.mem_nhds hw.2)).comp w
          (differentiableAt_pi.mpr fun i => by
            fin_cases i; exact differentiable_s1 w; exact differentiable_s2 w)).neg
          |>.differentiableWithinAt
      have hd2 : DifferentiableOn ℂ (fun w => k₁ (sPair w)) S := fun w hw =>
        ((hk₁.differentiableAt (Metric.isOpen_ball.mem_nhds hw.2)).comp w
          (differentiableAt_pi.mpr fun i => by
            fin_cases i; exact differentiable_s1 w; exact differentiable_s2 w))
          |>.differentiableWithinAt
      obtain ⟨t₁, ht₁h, ht₁p, ht₁ev⟩ := exists_lift_section hS_open le_rfl hS_sub yShift 1 hd1
      obtain ⟨t₂, ht₂h, ht₂p, ht₂ev⟩ := exists_lift_section hS_open le_rfl hS_sub (-yShift) 1 hd2
      have hVU : smallOpen hS_open ≤ U := by rintro _ ⟨w, hw, rfl⟩; exact (hbδ₀ hw.1).2.1
      set esec : bundleE.sec (smallOpen hS_open) :=
        (⟨t₁, ht₁h, fun m n z => by rw [ht₁p m n z, pow_one]⟩,
         ⟨t₂, ht₂h, fun m n z => by rw [ht₂p m n z, pow_one]⟩)
      refine ⟨smallOpen hS_open, hVU, esec, ⟨q, hqS, rfl⟩, Subtype.ext (funext fun z => ?_)⟩
      change -s2 z.1 * t₁ z + s1 z.1 * t₂ z = g.1 ⟨z.1, hVU z.2⟩
      rcases z.2 with ⟨w, hw, hqw⟩
      obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff z.1 w).mp hqw.symm
      have hzw : z.1 = w + periodVec omega0 m n := eq_add_of_sub_eq' hmn
      have hwV : w ∈ preimageSet omega0 (smallOpen hS_open) := ⟨w, hw, rfl⟩
      have hzeq : z = ⟨w + periodVec omega0 m n,
          shiftMemPreimage omega0 (smallOpen hS_open) m n ⟨w, hwV⟩⟩ :=
        Subtype.ext hzw
      have hzeqU : (⟨z.1, hVU z.2⟩ : preimageSet omega0 U) =
          ⟨w + periodVec omega0 m n, shiftMemPreimage omega0 U m n ⟨w, hVU hwV⟩⟩ :=
        Subtype.ext hzw
      have hbase : -s2 w * t₁ ⟨w, hwV⟩ + s1 w * t₂ ⟨w, hwV⟩ = g.1 ⟨w, hVU hwV⟩ := by
        rw [ht₁ev w hw, ht₂ev w hw, hegg ⟨w, hVU hwV⟩]
        have hd := hdiv (sPair w) hw.2
        rw [hleft w (hbδ₀ hw.1).1] at hd
        rw [hd]; simp only [sPair, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hp1 := ht₁p m n ⟨w, hwV⟩
      have hp2 := ht₂p m n ⟨w, hwV⟩
      have hpg := hg_th.2 m n ⟨w, hVU hwV⟩
      have h1 : t₁ z = thetaFactor omega0 n (w + yShift) * t₁ ⟨w, hwV⟩ := by
        rw [hzeq, hp1, pow_one]
      have h2 : t₂ z = thetaFactor omega0 n (w - yShift) * t₂ ⟨w, hwV⟩ := by
        rw [hzeq, hp2, pow_one, show w + -yShift = w - yShift by abel]
      have h3 : g.1 ⟨z.1, hVU z.2⟩ = thetaFactor omega0 n w ^ 2 * g.1 ⟨w, hVU hwV⟩ := by
        rw [hzeqU]; exact hpg
      rw [h1, h2, h3, hzw, s2_period, s1_period, ← hbase]
      linear_combination (-s2 w * t₁ ⟨w, hwV⟩ + s1 w * t₂ ⟨w, hwV⟩) *
        thetaFactor_shift_mul n w
    · obtain ⟨z0, rfl⟩ := Quotient.exists_rep x
      have hnz : s1 z0 ≠ 0 ∨ s2 z0 ≠ 0 := by
        by_contra hc; push Not at hc; exact hsupp ((s1_s2_zero_iff z0).mp hc)
      rcases hnz with hs1_nz | hs2_nz
      · set V := mkNonzeroOpen U s1 differentiable_s1 s1_period_nz
        have hVU : V ≤ U := fun _ hy => hy.1
        have hxV : quotMap omega0 z0 ∈ V := ⟨hxU, fun u hu => by
          obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff u z0).mp hu
          rw [eq_add_of_sub_eq' hmn, s1_period]
          exact mul_ne_zero (thetaFactor_ne_zero omega0 n _) hs1_nz⟩
        refine ⟨V, hVU, (0, divThetaByS1 U g.1 hg_th), hxV, Subtype.ext (funext fun z => ?_)⟩
        change -s2 z.1 * 0 + s1 z.1 * (g.1 ⟨z.1, hVU z.2⟩ / s1 z.1) = g.1 ⟨z.1, hVU z.2⟩
        rw [mul_zero, zero_add, mul_div_cancel₀ _ (z.2.2 z.1 rfl)]
      · set V := mkNonzeroOpen U s2 differentiable_s2 s2_period_nz
        have hVU : V ≤ U := fun _ hy => hy.1
        have hxV : quotMap omega0 z0 ∈ V := ⟨hxU, fun u hu => by
          obtain ⟨m, n, hmn⟩ := (quotMap_eq_iff u z0).mp hu
          rw [eq_add_of_sub_eq' hmn, s2_period]
          exact mul_ne_zero (thetaFactor_ne_zero omega0 n _) hs2_nz⟩
        refine ⟨V, hVU, (divThetaByS2 U g.1 hg_th, 0), hxV, Subtype.ext (funext fun z => ?_)⟩
        change -s2 z.1 * -(g.1 ⟨z.1, hVU z.2⟩ / s2 z.1) + s1 z.1 * 0 = g.1 ⟨z.1, hVU z.2⟩
        rw [mul_zero, add_zero, neg_mul_neg, mul_div_cancel₀ _ (z.2.2 z.1 rfl)]

private lemma omoduleHom_map_sub {F G : OModuleSheaf omega0} (φ : OModuleHom omega0 F G)
    (U : TopologicalSpace.Opens (AbelianSurface omega0)) (s t : F.sec U) :
    letI := F.instAdd U
    letI := G.instAdd U
    φ.app U (s - t) = φ.app U s - φ.app U t := by
  let _ := F.instAdd U
  let _ := G.instAdd U
  have hadd : φ.app U (s - t) + φ.app U t = φ.app U s := by
    rw [← φ.map_add U (s - t) t, sub_add_cancel]
  exact eq_sub_of_add_eq hadd

private lemma koszul_not_split :
    ¬ IsSplitExtension omega0 bundleE (twistedIdealSheaf omega0 2 subschemeZ) piHom := by
  rintro ⟨σ, hσ⟩
  set U := smallOpen (S := Metric.ball p0 (1 / 4)) Metric.isOpen_ball
  have hpU : quotMap omega0 p0 ∈ U := ⟨p0, Metric.mem_ball_self (by norm_num), rfl⟩
  obtain ⟨e₁, he₁h, he₁p, he₁nz, _⟩ := exists_local_frame p0 yShift 1
  obtain ⟨e₂, he₂h, he₂p, he₂nz, _⟩ := exists_local_frame p0 (-yShift) 1
  set b₁ : bundleE.sec U := (⟨e₁, he₁h, fun m n z => by simpa using he₁p m n z⟩, 0)
  set b₂ : bundleE.sec U := (0, ⟨e₂, he₂h, fun m n z => by simpa using he₂p m n z⟩)
  rcases koszul_isShortExact with ⟨hinj, hcomp0, hexact, _⟩
  let _ := bundleE.instAdd U
  let _ := bundleE.instMod U
  let _ := (twistedIdealSheaf omega0 2 subschemeZ).instAdd U
  have hker1 : piHom.app U (b₁ - σ.app U (piHom.app U b₁)) = 0 := by
    rw [omoduleHom_map_sub piHom U, hσ, sub_self]
  have hker2 : piHom.app U (b₂ - σ.app U (piHom.app U b₂)) = 0 := by
    rw [omoduleHom_map_sub piHom U, hσ, sub_self]
  obtain ⟨V₁, hV₁, r₁, hpV₁, hr₁⟩ := hexact U _ hker1 (quotMap omega0 p0) hpU
  obtain ⟨V₂, hV₂, r₂, hpV₂, hr₂⟩ := hexact U _ hker2 (quotMap omega0 p0) hpU
  set V := V₁ ⊓ V₂
  have hVU : V ≤ U := le_trans inf_le_left hV₁
  have hpV : quotMap omega0 p0 ∈ V := ⟨hpV₁, hpV₂⟩
  let _ := bundleE.instAdd V
  let _ := bundleE.instMod V
  let _ := (twistedIdealSheaf omega0 2 subschemeZ).instAdd V
  let _ := (twistedIdealSheaf omega0 2 subschemeZ).instMod V
  set a₁ : structureRing omega0 V :=
    ⟨fun z => s1 z.1 / e₁ ⟨z.1, hVU z.2⟩,
      div_by_frame_holo hVU ⟨s1, differentiable_s1.differentiableOn, fun _ => rfl⟩ he₁h he₁nz,
      fun m n z => by
        dsimp only; rw [s1_period, he₁p m n ⟨z.1, hVU z.2⟩, pow_one,
          mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _)]⟩
  set a₂ : structureRing omega0 V :=
    ⟨fun z => s2 z.1 / e₂ ⟨z.1, hVU z.2⟩,
      div_by_frame_holo hVU ⟨s2, differentiable_s2.differentiableOn, fun _ => rfl⟩ he₂h he₂nz,
      fun m n z => by
        dsimp only; rw [s2_period, he₂p m n ⟨z.1, hVU z.2⟩, pow_one,
          show z.1 + -yShift = z.1 - yShift by abel,
          mul_div_mul_left _ _ (thetaFactor_ne_zero omega0 n _)]⟩
  set r₁V : structureRing omega0 V := resRing omega0 inf_le_left r₁
  set r₂V : structureRing omega0 V := resRing omega0 inf_le_right r₂
  have hr₁V : iotaHom.app V r₁V =
      bundleE.res hVU b₁ - σ.app V (piHom.app V (bundleE.res hVU b₁)) := by
    have h := congr_arg (bundleE.res (inf_le_left : V ≤ V₁)) hr₁
    rw [← iotaHom.naturality, bundleE.res_comp] at h
    refine h.trans ?_
    change bundleE.res hVU (b₁ - σ.app U (piHom.app U b₁)) = _
    have hsub : bundleE.res hVU (b₁ - σ.app U (piHom.app U b₁)) =
        bundleE.res hVU b₁ - bundleE.res hVU (σ.app U (piHom.app U b₁)) := rfl
    rw [hsub, ← σ.naturality, ← piHom.naturality]
  have hr₂V : iotaHom.app V r₂V =
      bundleE.res hVU b₂ - σ.app V (piHom.app V (bundleE.res hVU b₂)) := by
    have h := congr_arg (bundleE.res (inf_le_right : V ≤ V₂)) hr₂
    rw [← iotaHom.naturality, bundleE.res_comp] at h
    refine h.trans ?_
    have hsub : bundleE.res hVU (b₂ - σ.app U (piHom.app U b₂)) =
        bundleE.res hVU b₂ - bundleE.res hVU (σ.app U (piHom.app U b₂)) := rfl
    rw [hsub, ← σ.naturality, ← piHom.naturality]
  have hcomb : a₁ • bundleE.res hVU b₁ + a₂ • bundleE.res hVU b₂ = iotaHom.app V (1 : structureRing omega0 V) := by
    refine Prod.ext (Subtype.ext (funext fun z => ?_)) (Subtype.ext (funext fun z => ?_))
    · show s1 z.1 / e₁ ⟨z.1, hVU z.2⟩ * e₁ ⟨z.1, hVU z.2⟩ + a₂.1 z * 0 = 1 * s1 z.1
      rw [mul_zero, add_zero, one_mul, div_mul_cancel₀ _ (he₁nz ⟨z.1, hVU z.2⟩)]
    · show a₁.1 z * 0 + s2 z.1 / e₂ ⟨z.1, hVU z.2⟩ * e₂ ⟨z.1, hVU z.2⟩ = 1 * s2 z.1
      rw [mul_zero, zero_add, one_mul, div_mul_cancel₀ _ (he₂nz ⟨z.1, hVU z.2⟩)]
  have hσ0 : σ.app V (0 : (twistedIdealSheaf omega0 2 subschemeZ).sec V) = 0 := by
    have := omoduleHom_map_sub σ V 0 0; simpa using this
  have hiota_eq : iotaHom.app V (a₁ * r₁V + a₂ * r₂V : structureRing omega0 V) =
      iotaHom.app V (1 : structureRing omega0 V) := by
    calc iotaHom.app V (a₁ * r₁V + a₂ * r₂V : structureRing omega0 V)
        = a₁ • iotaHom.app V r₁V + a₂ • iotaHom.app V r₂V := by
            exact (iotaHom.map_add V (a₁ * r₁V : structureRing omega0 V)
              (a₂ * r₂V : structureRing omega0 V)).trans (congr_arg₂ (· + ·)
              (iotaHom.map_smul V a₁ r₁V) (iotaHom.map_smul V a₂ r₂V))
      _ = (a₁ • bundleE.res hVU b₁ + a₂ • bundleE.res hVU b₂) -
            σ.app V (piHom.app V (a₁ • bundleE.res hVU b₁ + a₂ • bundleE.res hVU b₂)) := by
            rw [hr₁V, hr₂V, smul_sub, smul_sub, ← σ.map_smul, ← σ.map_smul,
              ← piHom.map_smul, ← piHom.map_smul, piHom.map_add, σ.map_add]
            abel
      _ = iotaHom.app V (1 : structureRing omega0 V) - σ.app V (piHom.app V (iotaHom.app V (1 : structureRing omega0 V))) := by rw [hcomb]
      _ = iotaHom.app V (1 : structureRing omega0 V) := by
            rw [hcomp0 V (1 : structureRing omega0 V)]; change _ - σ.app V 0 = _; rw [hσ0, sub_zero]
  have hone : a₁ * r₁V + a₂ * r₂V = 1 := hinj V hiota_eq
  have hev := congr_fun (congr_arg Subtype.val hone) ⟨p0, hpV⟩
  change s1 p0 / e₁ ⟨p0, hpU⟩ * r₁V.1 ⟨p0, hpV⟩ +
    s2 p0 / e₂ ⟨p0, hpU⟩ * r₂V.1 ⟨p0, hpV⟩ = 1 at hev
  simp [s1_s2_p0.1, s1_s2_p0.2] at hev

private lemma bundleE_not_simple : ¬ IsSimpleOModule omega0 bundleE := by
  intro hsimp
  set proj : OModuleHom omega0 bundleE bundleE :=
    { app := fun _ p => (p.1, 0)
      map_add := fun _ p q => Prod.ext rfl (add_zero 0).symm
      map_smul := fun _ f p => Prod.ext rfl (smul_zero f).symm
      naturality := fun _ _ => rfl }
  obtain ⟨c, hc, _⟩ := hsimp proj
  set U := smallOpen (S := Metric.ball p0 (1 / 4)) Metric.isOpen_ball
  have hm : p0 ∈ Metric.ball p0 (1 / 4) := Metric.mem_ball_self (by norm_num)
  obtain ⟨e₁, he₁h, he₁p, _, he₁ev⟩ := exists_local_frame p0 yShift 1
  obtain ⟨e₂, he₂h, he₂p, _, he₂ev⟩ := exists_local_frame p0 (-yShift) 1
  set b₁ : bundleE.sec U := (⟨e₁, he₁h, fun m n z => by simpa using he₁p m n z⟩, 0)
  set b₂ : bundleE.sec U := (0, ⟨e₂, he₂h, fun m n z => by simpa using he₂p m n z⟩)
  have hc1 : (1 : ℂ) = c := by
    have h := congr_fun (congr_arg (fun p : bundleE.sec U => p.1.1) (hc U b₁)) ⟨p0, ⟨p0, hm, rfl⟩⟩
    change e₁ ⟨p0, ⟨p0, hm, rfl⟩⟩ = c * e₁ ⟨p0, ⟨p0, hm, rfl⟩⟩ at h
    rw [he₁ev p0 hm, mul_one] at h; exact h
  have hc0 : (0 : ℂ) = c := by
    have h := congr_fun (congr_arg (fun p : bundleE.sec U => p.2.1) (hc U b₂)) ⟨p0, ⟨p0, hm, rfl⟩⟩
    change (0 : ℂ) = c * e₂ ⟨p0, ⟨p0, hm, rfl⟩⟩ at h
    rw [he₂ev p0 hm, mul_one] at h; exact h
  exact one_ne_zero (hc1.trans hc0.symm)

private theorem main_disproof : ¬ (type_of% @OMA.S_mo_215080.main) := by
  intro hmain
  exact bundleE_not_simple
    (hmain omega0 omega0_isGenusTwoJacobian bundleE bundleE_isLocallyFreeRankTwo
      subschemeZ subschemeZ_isZeroDimLengthTwo iotaHom piHom
      koszul_isShortExact koszul_not_split)

end MO215080Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215080.main) :=
  MO215080Proof.main_disproof
