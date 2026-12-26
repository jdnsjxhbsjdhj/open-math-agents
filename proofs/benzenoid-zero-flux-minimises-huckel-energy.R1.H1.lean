import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H1: hypothesis H1 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1
-- Credit: @leonardofz

namespace BenzenoidR1H1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Polynomial Matrix Complex Real

/-- The six corners of cell `(a, b)` in cyclic order around the hexagon. -/
private def hexVert (a b : ℤ) : Fin 6 → ℤ × ℤ × Bool
  | 0 => (a, b, true)
  | 1 => (a - 1, b, false)
  | 2 => (a - 1, b, true)
  | 3 => (a - 1, b - 1, false)
  | 4 => (a, b - 1, true)
  | 5 => (a, b - 1, false)

private lemma hexVert_injective (a b : ℤ) : Function.Injective (hexVert a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hexVert] at h <;> try rfl
  all_goals omega

private lemma hexVert_mem (a b : ℤ) (i : Fin 6) : hexVert a b i ∈ verts {(a, b)} := by
  unfold verts corners
  fin_cases i <;> simp [hexVert]

private lemma mem_verts_singleton_iff (a b : ℤ) (v : ℤ × ℤ × Bool) :
    v ∈ verts {(a, b)} ↔ ∃ i : Fin 6, hexVert a b i = v := by
  constructor
  · intro hv
    unfold verts corners at hv
    simp only [Finset.singleton_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
  · rintro ⟨i, rfl⟩
    exact hexVert_mem a b i

private noncomputable def hexEquiv (a b : ℤ) : Fin 6 ≃ verts {(a, b)} :=
  Equiv.ofBijective (fun i => ⟨hexVert a b i, hexVert_mem a b i⟩)
    ⟨fun i j h => hexVert_injective a b (congrArg Subtype.val h),
     fun ⟨v, hv⟩ => by
       obtain ⟨i, hi⟩ := (mem_verts_singleton_iff a b v).mp hv
       exact ⟨i, Subtype.ext hi⟩⟩

private lemma hexEquiv_apply (a b : ℤ) (i : Fin 6) : (hexEquiv a b i).1 = hexVert a b i := rfl

private def isCycleEdge (i j : Fin 6) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) ||
  (i == 4 && j == 5) || (i == 5 && j == 4) ||
  (i == 5 && j == 0) || (i == 0 && j == 5)

private lemma isEdge_hexVert_iff (a b : ℤ) (i j : Fin 6) :
    IsEdge {(a, b)} (hexVert a b i) (hexVert a b j) ↔ isCycleEdge i j = true := by
  have hshift : ∀ (u : ℤ × ℤ × Bool),
      cellsOf (u.1 + a, u.2.1 + b, u.2.2) =
        (cellsOf u).image (fun p => (p.1 + a, p.2 + b)) := by
    rintro ⟨x, y, c⟩
    cases c <;> ext ⟨p, q⟩ <;> simp [cellsOf] <;> omega
  have h_eq : IsEdge {(a, b)} (hexVert a b i) (hexVert a b j) ↔
      IsEdge {(0, 0)} (hexVert 0 0 i) (hexVert 0 0 j) := by
    have hhv : ∀ k : Fin 6,
        hexVert a b k = ((hexVert 0 0 k).1 + a, (hexVert 0 0 k).2.1 + b, (hexVert 0 0 k).2.2) := by
      intro k; fin_cases k <;> simp [hexVert] <;> omega
    rw [hhv i, hhv j]
    unfold IsEdge
    have hinj : Function.Injective (fun p : ℤ × ℤ => (p.1 + a, p.2 + b)) := by
      rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    rw [hshift, hshift, ← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
    constructor
    · rintro ⟨hne, hc, d, hd, hdm⟩
      simp only [Finset.mem_singleton] at hdm
      subst hdm
      simp only [Finset.mem_image] at hd
      obtain ⟨d0, hd0, hdeq⟩ := hd
      have hd0_eq : d0 = (0, 0) := by
        rcases d0 with ⟨x, y⟩
        simp only [Prod.mk.injEq] at hdeq
        ext <;> omega
      subst hd0_eq
      refine ⟨?_, hc, (0, 0), hd0, Finset.mem_singleton_self _⟩
      intro heq
      apply hne
      rw [heq]
    · rintro ⟨hne, hc, d, hd, hdm⟩
      simp only [Finset.mem_singleton] at hdm
      subst hdm
      refine ⟨?_, hc, (a, b), ?_, Finset.mem_singleton_self _⟩
      · intro heq
        apply hne
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext (by omega) heq.2.2)
      · exact Finset.mem_image.mpr ⟨(0, 0), hd, by simp⟩
  rw [h_eq]
  fin_cases i <;> fin_cases j <;> simp [IsEdge, hexVert, cellsOf, isCycleEdge] <;> decide

/-- Canonical 6x6 magnetic cycle matrix with flux `Φ` on the edge `(5, 0)`. -/
private noncomputable def cycleMat (Φ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 5) then Complex.exp (-(Complex.I * Φ))
    else if (i = 5 ∧ j = 0) then Complex.exp (Complex.I * Φ)
    else if isCycleEdge i j then 1
    else 0

private lemma det_cycle6_poly {R : Type*} [CommRing R] (x a b : R) :
    Matrix.det !![x, -1, 0, 0, 0, -a;
                  -1, x, -1, 0, 0, 0;
                  0, -1, x, -1, 0, 0;
                  0, 0, -1, x, -1, 0;
                  0, 0, 0, -1, x, -1;
                  -b, 0, 0, 0, -1, x] =
      x ^ 6 - 5 * x ^ 4 + 6 * x ^ 2 - 1 - a * b * (x ^ 4 - 3 * x ^ 2 + 1) - a - b := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private lemma charpoly_cycleMat (Φ : ℝ) :
    (cycleMat Φ).charpoly =
      X ^ 6 - C (6 : ℂ) * X ^ 4 + C (9 : ℂ) * X ^ 2 -
        C ((2 : ℂ) + 2 * (Real.cos Φ : ℂ)) := by
  have hcos : Complex.exp (Complex.I * Φ) + Complex.exp (-(Complex.I * Φ)) =
      2 * (Real.cos Φ : ℂ) := by
    have h1 : Complex.exp (Complex.I * Φ) = (Real.cos Φ : ℂ) + (Real.sin Φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : Complex.exp (-(Complex.I * Φ)) = (Real.cos Φ : ℂ) - (Real.sin Φ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (Φ : ℂ)) = (-(Φ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [h1, h2]
    ring
  have hprod : Complex.exp (Complex.I * Φ) * Complex.exp (-(Complex.I * Φ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  set z : ℂ := Complex.exp (Complex.I * Φ)
  set w : ℂ := Complex.exp (-(Complex.I * Φ))
  have hmat : (cycleMat Φ).charmatrix =
      !![X, -1, 0, 0, 0, -C w;
         -1, X, -1, 0, 0, 0;
         0, -1, X, -1, 0, 0;
         0, 0, -1, X, -1, 0;
         0, 0, 0, -1, X, -1;
         -C z, 0, 0, 0, -1, X] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.diagonal, cycleMat, isCycleEdge, z, w]
  rw [Matrix.charpoly, hmat, det_cycle6_poly]
  have hCsum : C z + C w = C (2 * (Real.cos Φ : ℂ)) := by
    rw [← map_add, hcos]
  have hCprod : C w * C z = 1 := by
    rw [← map_mul, mul_comm, hprod, map_one]
  have hC2 : C ((2 : ℂ) + 2 * (Real.cos Φ : ℂ)) = 2 + C (2 * (Real.cos Φ : ℂ)) := by
    rw [map_add, map_ofNat]
  rw [hC2, ← hCsum, hCprod, map_ofNat, map_ofNat]
  ring

private lemma cycleMat_poly_factor (Φ : ℝ) :
    let α : ℝ := Φ / 6
    let r0 : ℝ := 2 * Real.cos α
    let r1 : ℝ := 2 * Real.cos (α + Real.pi / 3)
    let r2 : ℝ := 2 * Real.cos (α + 2 * Real.pi / 3)
    X ^ 6 - C (6 : ℂ) * X ^ 4 + C (9 : ℂ) * X ^ 2 -
        C ((2 : ℂ) + 2 * (Real.cos Φ : ℂ)) =
      (X - C (r0 : ℂ)) * (X - C ((-r0 : ℝ) : ℂ)) *
      (X - C (r1 : ℂ)) * (X - C ((-r1 : ℝ) : ℂ)) *
      (X - C (r2 : ℂ)) * (X - C ((-r2 : ℝ) : ℂ)) := by
  intro α r0 r1 r2
  set c : ℝ := Real.cos α
  set s : ℝ := Real.sin α
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hr0 : r0 = 2 * c := rfl
  have hr1 : r1 = c - √3 * s := by
    dsimp only [r1]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have hr2 : r2 = -c - √3 * s := by
    dsimp only [r2]
    have h23 : α + 2 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi / 3 := by ring
    rw [h23, Real.cos_add, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(1 / 2 : ℝ) * c) * hsq3 + (-(1 / 2 : ℝ) * s) * (0 : ℝ)
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : (√3 : ℝ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq3]; norm_num
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [hcs]
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
  have hsum : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 6 := by
    rw [hr0, hr1, hr2]
    ring_nf
    rw [hsq3, hs2]
    ring
  have hpair : r0 ^ 2 * r1 ^ 2 + r1 ^ 2 * r2 ^ 2 + r2 ^ 2 * r0 ^ 2 = 9 := by
    rw [hr0, hr1, hr2]
    ring_nf
    rw [hsq3_4, hsq3, hs4, hs2]
    ring
  have hcosPhi : 2 + 2 * Real.cos Φ = (r0 * r1 * r2) ^ 2 := by
    have h6 : Φ = 2 * (3 * α) := by dsimp only [α]; ring
    have hcos2 : Real.cos (2 * (3 * α)) = 2 * Real.cos (3 * α) ^ 2 - 1 := Real.cos_two_mul (3 * α)
    have hcos3 : Real.cos (3 * α) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul α
    rw [h6, hcos2, hcos3, hr0, hr1, hr2]
    ring_nf
    rw [hsq3_4, hsq3, hs4, hs2]
    ring
  -- Lift the 3 real Vieta identities to ℂ
  have hsumC : (r0 : ℂ) ^ 2 + (r1 : ℂ) ^ 2 + (r2 : ℂ) ^ 2 = 6 := by exact_mod_cast hsum
  have hpairC : (r0 : ℂ) ^ 2 * (r1 : ℂ) ^ 2 + (r1 : ℂ) ^ 2 * (r2 : ℂ) ^ 2 +
      (r2 : ℂ) ^ 2 * (r0 : ℂ) ^ 2 = 9 := by exact_mod_cast hpair
  have hprodC : (2 : ℂ) + 2 * (Real.cos Φ : ℂ) = ((r0 : ℂ) * (r1 : ℂ) * (r2 : ℂ)) ^ 2 := by
    exact_mod_cast hcosPhi
  rw [hprodC]
  simp only [Complex.ofReal_neg, map_neg]
  have hCsum : C (6 : ℂ) = C ((r0 : ℂ) ^ 2 + (r1 : ℂ) ^ 2 + (r2 : ℂ) ^ 2) := by rw [hsumC]
  have hCpair : C (9 : ℂ) = C ((r0 : ℂ) ^ 2 * (r1 : ℂ) ^ 2 + (r1 : ℂ) ^ 2 * (r2 : ℂ) ^ 2 +
      (r2 : ℂ) ^ 2 * (r0 : ℂ) ^ 2) := by rw [hpairC]
  rw [hCsum, hCpair]
  simp only [map_add, map_mul, map_pow]
  ring

private lemma traceAbs_cycleMat (Φ : ℝ) :
    traceAbs (cycleMat Φ) =
      2 * (|2 * Real.cos (Φ / 6)| +
           |2 * Real.cos (Φ / 6 + Real.pi / 3)| +
           |2 * Real.cos (Φ / 6 + 2 * Real.pi / 3)|) := by
  unfold traceAbs
  rw [charpoly_cycleMat, cycleMat_poly_factor]
  set r0 : ℝ := 2 * Real.cos (Φ / 6)
  set r1 : ℝ := 2 * Real.cos (Φ / 6 + Real.pi / 3)
  set r2 : ℝ := 2 * Real.cos (Φ / 6 + 2 * Real.pi / 3)
  have hne : ∀ a : ℂ, (X - C a : Polynomial ℂ) ≠ 0 := fun a => Polynomial.X_sub_C_ne_zero a
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (hne _) (hne _))]
  simp only [Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.norm_real, Real.norm_eq_abs,
    abs_neg]
  ring

private lemma abs_sum_three_cos_le (α : ℝ) :
    |2 * Real.cos α| + |2 * Real.cos (α + Real.pi / 3)| +
      |2 * Real.cos (α + 2 * Real.pi / 3)| ≤ 4 := by
  set r0 : ℝ := 2 * Real.cos α
  set r1 : ℝ := 2 * Real.cos (α + Real.pi / 3)
  set r2 : ℝ := 2 * Real.cos (α + 2 * Real.pi / 3)
  have hrel : r1 - r2 = r0 := by
    dsimp only [r0, r1, r2]
    have h23 : α + 2 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi / 3 := by ring
    rw [h23]
    simp only [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination (Real.cos α / 2) * hsq3
  have hb0 : |r0| ≤ 2 := by
    dsimp only [r0]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_cos_le_one α]
  have hb1 : |r1| ≤ 2 := by
    dsimp only [r1]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_cos_le_one (α + Real.pi / 3)]
  have hb2 : |r2| ≤ 2 := by
    dsimp only [r2]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_cos_le_one (α + 2 * Real.pi / 3)]
  rcases abs_cases r0 with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
  rcases abs_cases r1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases r2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  linarith

private lemma traceAbs_cycleMat_zero : traceAbs (cycleMat 0) = 8 := by
  rw [traceAbs_cycleMat]
  simp only [zero_div, zero_add, Real.cos_zero, Real.cos_pi_div_three]
  have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [h23]
  norm_num

private lemma traceAbs_single_cell (a b : ℤ)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian {(a, b)} θ) =
      traceAbs (cycleMat
        (θ (hexVert a b 0) (hexVert a b 1) + θ (hexVert a b 1) (hexVert a b 2) +
         θ (hexVert a b 2) (hexVert a b 3) + θ (hexVert a b 3) (hexVert a b 4) +
         θ (hexVert a b 4) (hexVert a b 5) + θ (hexVert a b 5) (hexVert a b 0))) := by
  classical
  let v := hexVert a b
  let φ0 : ℝ := 0
  let φ1 : ℝ := θ (v 0) (v 1)
  let φ2 : ℝ := φ1 + θ (v 1) (v 2)
  let φ3 : ℝ := φ2 + θ (v 2) (v 3)
  let φ4 : ℝ := φ3 + θ (v 3) (v 4)
  let φ5 : ℝ := φ4 + θ (v 4) (v 5)
  let Φ : ℝ := φ5 + θ (v 5) (v 0)
  let φ : ℤ × ℤ × Bool → ℝ := fun u =>
    if u = v 0 then φ0
    else if u = v 1 then φ1
    else if u = v 2 then φ2
    else if u = v 3 then φ3
    else if u = v 4 then φ4
    else if u = v 5 then φ5
    else 0
  have hφ : ∀ i : Fin 6, φ (v i) = match i with
      | 0 => φ0 | 1 => φ1 | 2 => φ2 | 3 => φ3 | 4 => φ4 | 5 => φ5 := by
    intro i
    have hinj := hexVert_injective a b
    fin_cases i <;> simp only [φ, v] <;>
      simp [show ∀ i j : Fin 6, i ≠ j → hexVert a b i ≠ hexVert a b j from
        fun i j h heq => h (hinj heq)]
  change traceAbs (hamiltonian {(a, b)} θ) = traceAbs (cycleMat Φ)
  rw [← traceAbs_gauge {(a, b)} θ φ]
  let e := hexEquiv a b
  have hreindex :
      (hamiltonian {(a, b)} fun u w => θ u w + φ u - φ w).reindex e.symm e.symm =
        cycleMat Φ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      hamiltonian, e, hexEquiv_apply, isEdge_hexVert_iff]
    fin_cases i <;> fin_cases j <;>
      simp [cycleMat, isCycleEdge]
    all_goals
      change Complex.exp (Complex.I * ((θ (v _) (v _) : ℂ) + (φ (v _) : ℂ) - (φ (v _) : ℂ))) = _
      rw [hφ, hφ]
      dsimp only [φ0, φ1, φ2, φ3, φ4, φ5, Φ]
      try (rw [show θ (v 1) (v 0) = -θ (v 0) (v 1) from hskew _ _])
      try (rw [show θ (v 2) (v 1) = -θ (v 1) (v 2) from hskew _ _])
      try (rw [show θ (v 3) (v 2) = -θ (v 2) (v 3) from hskew _ _])
      try (rw [show θ (v 4) (v 3) = -θ (v 3) (v 4) from hskew _ _])
      try (rw [show θ (v 5) (v 4) = -θ (v 4) (v 5) from hskew _ _])
      try (rw [show θ (v 0) (v 5) = -θ (v 5) (v 0) from hskew _ _])
      push_cast
      first
      | (rw [show Complex.I * _ = 0 by ring]; exact Complex.exp_zero)
      | (congr 1; ring)
  unfold traceAbs
  rw [← hreindex, Matrix.charpoly_reindex]

private lemma traceAbs_cycleMat_le_eight (Φ : ℝ) : traceAbs (cycleMat Φ) ≤ 8 := by
  rw [traceAbs_cycleMat]
  linarith [abs_sum_three_cos_le (Φ / 6)]

end BenzenoidR1H1

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.H1 := by
  intro H _ hcard θ hskew _
  obtain ⟨⟨a, b⟩, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [BenzenoidR1H1.traceAbs_single_cell a b θ hskew,
    BenzenoidR1H1.traceAbs_single_cell a b (fun _ _ => 0) (fun _ _ => by simp)]
  simp only [add_zero]
  rw [BenzenoidR1H1.traceAbs_cycleMat_zero]
  exact BenzenoidR1H1.traceAbs_cycleMat_le_eight _
