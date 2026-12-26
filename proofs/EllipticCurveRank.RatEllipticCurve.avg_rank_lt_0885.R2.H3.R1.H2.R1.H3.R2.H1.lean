import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1

open scoped BigOperators Classical nonZeroDivisors

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private def hessP (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 3 * f.1 * f.2.2.1
private def hessQ (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 * f.2.2.1 - 9 * f.1 * f.2.2.2
private def hessR (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.2.1 ^ 2 - 3 * f.2.1 * f.2.2.2

private def hessEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  hessP f * x ^ 2 + hessQ f * x * y + hessR f * y ^ 2

private def fundDisc (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma mem_cubicOrbit_self (f : ℤ × ℤ × ℤ × ℤ) : f ∈ cubicOrbit f :=
  ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩

private lemma hessEval_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    hessEval (cubicAct p q r s f) x y =
      (p * s - q * r) ^ 2 * hessEval f (p * x + q * y) (r * x + s * y) := by
  rcases f with ⟨a, b, c, d⟩
  simp only [hessEval, hessP, hessQ, hessR, cubicAct]
  ring

private lemma ring_disc_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    b' ^ 2 * c' ^ 2 - 4 * a' * c' ^ 3 - 4 * b' ^ 3 * d' -
      27 * a' ^ 2 * d' ^ 2 + 18 * a' * b' * c' * d' =
      -27 * A ^ 2 * B ^ 2 * (u₁ * v₂ - v₁ * u₂) ^ 6 := by
  dsimp only; ring

private lemma ring_hessP_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    b' ^ 2 - 3 * a' * c' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₁ * v₁) := by
  dsimp only; ring

private lemma ring_hessQ_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    b' * c' - 9 * a' * d' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₁ * v₂ + v₁ * u₂) := by
  dsimp only; ring

private lemma ring_hessR_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    c' ^ 2 - 3 * b' * d' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₂ * v₂) := by
  dsimp only; ring

private lemma mod4_sq_sub (p q d : ℤ) (h : (4 : ℤ) ∣ p ^ 2 - d * q ^ 2) :
    (d % 4 = 1 → (2 : ℤ) ∣ p - q) ∧ ((d % 4 = 2 ∨ d % 4 = 3) → (2 : ℤ) ∣ p ∧ (2 : ℤ) ∣ q) := by
  obtain ⟨k, hk⟩ := h
  have hp2 : p = 2 * (p / 2) + p % 2 := by omega
  have hq2 : q = 2 * (q / 2) + q % 2 := by omega
  have hd4 : d = 4 * (d / 4) + d % 4 := by omega
  have hmod : (4 : ℤ) ∣ (p % 2) ^ 2 - (d % 4) * (q % 2) ^ 2 := by
    refine ⟨k - (p / 2) ^ 2 - (p / 2) * (p % 2) + (d / 4) * q ^ 2 +
      (d % 4) * ((q / 2) ^ 2 + (q / 2) * (q % 2)), ?_⟩
    linear_combination hk - (p + 2 * (p / 2) + p % 2) * hp2 +
      (d % 4) * (q + 2 * (q / 2) + q % 2) * hq2 + q ^ 2 * hd4
  obtain ⟨m, hm⟩ := hmod
  have hbp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hbq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  constructor
  · intro hd1
    rw [hd1] at hm
    rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
    · omega
    · rw [hp0, hq1] at hm; omega
    · rw [hp1, hq0] at hm; omega
    · omega
  · intro hd23
    rcases hd23 with hd2 | hd3
    · rw [hd2] at hm
      rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
      · exact ⟨by omega, by omega⟩
      · rw [hp0, hq1] at hm; omega
      · rw [hp1, hq0] at hm; omega
      · rw [hp1, hq1] at hm; omega
    · rw [hd3] at hm
      rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
      · exact ⟨by omega, by omega⟩
      · rw [hp0, hq1] at hm; omega
      · rw [hp1, hq0] at hm; omega
      · rw [hp1, hq1] at hm; omega

private lemma int_of_rat_sq_mul_squarefree (d : ℤ) (hd_sq : Squarefree d) {q : ℚ}
    (hq : ∃ k : ℤ, q ^ 2 * (d : ℚ) = (k : ℚ)) : ∃ m : ℤ, q = (m : ℚ) := by
  rcases hq with ⟨k, hk⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
  rw [hq_eq] at hk
  have hint_q : ((q.num ^ 2 * d : ℤ) : ℚ) = (((q.den : ℤ) ^ 2 * k : ℤ) : ℚ) := by
    push_cast
    have hmul := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hk
    field_simp [hden_ne] at hmul
    linarith
  have hint : q.num ^ 2 * d = (q.den : ℤ) ^ 2 * k := Int.cast_injective hint_q
  have hdvd : (q.den : ℤ) * (q.den : ℤ) ∣ q.num ^ 2 * d := ⟨k, by linarith⟩
  have hcop_nat : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
  have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 * d.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul, Int.natAbs_pow, sq] using h1
  have hden2_dvd_d : q.den ^ 2 ∣ d.natAbs := hcop_nat.dvd_of_dvd_mul_left hdvd_nat
  have hden_unit_nat : IsUnit (q.den : ℤ) := by
    apply hd_sq (q.den : ℤ)
    have h2 : ((q.den ^ 2 : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hden2_dvd_d
    have h3 : (d.natAbs : ℤ) ∣ d := by
      rcases Int.natAbs_eq d with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
    have h4 : (q.den : ℤ) * (q.den : ℤ) = ((q.den ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h4]
    exact h2.trans h3
  have hden1 : q.den = 1 := by
    have := Int.isUnit_iff_natAbs_eq.mp hden_unit_nat
    simpa using this
  refine ⟨q.num, ?_⟩
  rw [hq_eq, hden1]; simp

private lemma P_monic (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num : 2 ≠ 0)

private lemma P_ne_zero (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
  (P_monic d).ne_zero

private lemma P_natDegree (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ).natDegree = 2 := by
  simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (d : ℚ))

private lemma pb_dim (d : ℤ) : (AdjoinRoot.powerBasis (P_ne_zero d)).dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, P_natDegree]

section QuadField

variable (d : ℤ) [hfact : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))]

private lemma d_not_rat_sq (q : ℚ) : q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := hfact.out
  have hroot : Polynomial.IsRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) q := by
    simp [Polynomial.IsRoot, hq]
  have hdvd : Polynomial.X - Polynomial.C q ∣ Polynomial.X ^ 2 - Polynomial.C (d : ℚ) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨g, hg⟩
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have hdeg : (Polynomial.X - Polynomial.C q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  · have hdeg := congrArg Polynomial.natDegree hg
    rw [P_natDegree, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q) hu.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg
    omega

private noncomputable def θ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))

private lemma θ_sq : (θ d) ^ 2 = ((d : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  have h1 : (θ d) ^ 2 = AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) (d : ℚ) :=
    sub_eq_zero.mp h
  simpa [Rat.cast_def] using h1

private noncomputable def basisK :
    Module.Basis (Fin 2) ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  (AdjoinRoot.powerBasis (P_ne_zero d)).basis.reindex (finCongr (pb_dim d))

private lemma basisK_zero : basisK d 0 = 1 := by
  dsimp only [basisK]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hval : ((finCongr (pb_dim d)).symm 0 : ℕ) = 0 := rfl
  rw [hval, pow_zero]

private lemma basisK_one : basisK d 1 = θ d := by
  dsimp only [basisK]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hval : ((finCongr (pb_dim d)).symm 1 : ℕ) = 1 := rfl
  rw [hval, pow_one, AdjoinRoot.powerBasis_gen]
  rfl

private noncomputable def reK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ] ℚ :=
  (basisK d).coord 0

private noncomputable def imK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ] ℚ :=
  (basisK d).coord 1

private lemma eq_reK_add_imK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z = (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d := by
  have h := ((basisK d).sum_repr z).symm
  rw [Fin.sum_univ_two, basisK_zero, basisK_one] at h
  simpa [reK, imK, Algebra.smul_def] using h

private lemma reK_ratCast (q : ℚ) :
    reK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q := by
  have h : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q • basisK d 0 := by
    rw [basisK_zero, Algebra.smul_def, mul_one]; rfl
  rw [h, map_smul]; simp [reK]

private lemma imK_ratCast (q : ℚ) :
    imK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
  have h : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q • basisK d 0 := by
    rw [basisK_zero, Algebra.smul_def, mul_one]; rfl
  rw [h, map_smul]; simp [imK]

private lemma reK_θ : reK d (θ d) = 0 := by
  rw [← basisK_one]; simp [reK]

private lemma imK_θ : imK d (θ d) = 1 := by
  rw [← basisK_one]; simp [imK]

private lemma eq_of_reK_imK {z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))}
    (h1 : reK d z = reK d w) (h2 : imK d z = imK d w) : z = w := by
  rw [eq_reK_add_imK d z, eq_reK_add_imK d w, h1, h2]

private lemma mul_expand (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z * w =
      ((reK d z * reK d w + (d : ℚ) * imK d z * imK d w : ℚ) :
        AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (reK d z * imK d w + imK d z * reK d w) • θ d := by
  conv_lhs => rw [eq_reK_add_imK d z, eq_reK_add_imK d w]
  have hθ2 : θ d * θ d = (d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
    rw [← pow_two (θ d), θ_sq, Rat.cast_intCast]
  have hsmul : ∀ q : ℚ, q • θ d = (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d :=
    fun q => by rw [Algebra.smul_def]; rfl
  rw [hsmul]
  push_cast
  linear_combination ((imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
    (imK d w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * hθ2

private lemma reK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    reK d (z * w) = reK d z * reK d w + (d : ℚ) * imK d z * imK d w := by
  rw [mul_expand, map_add, map_smul, reK_ratCast, reK_θ]; ring

private lemma imK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    imK d (z * w) = reK d z * imK d w + imK d z * reK d w := by
  rw [mul_expand, map_add, map_smul, imK_ratCast, imK_θ]; ring

private noncomputable def normK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) : ℚ :=
  (reK d z) ^ 2 - (d : ℚ) * (imK d z) ^ 2

private lemma normK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    normK d (z * w) = normK d z * normK d w := by
  simp only [normK, reK_mul, imK_mul]; ring

private lemma normK_ratCast (q : ℚ) :
    normK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q ^ 2 := by
  dsimp only [normK]; rw [reK_ratCast, imK_ratCast]; ring

private lemma normK_eq_zero_iff (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    normK d z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_cases him : imK d z = 0
    · have hre : reK d z = 0 := by simp only [normK, him] at h; nlinarith
      exact eq_of_reK_imK d (by simpa using hre) (by simpa using him)
    · exfalso
      apply d_not_rat_sq d (reK d z / imK d z)
      field_simp [him]; dsimp only [normK] at h; linarith
  · rintro rfl; simp [normK]

private noncomputable def conjKHom :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) (Algebra.ofId ℚ _) (-(θ d)) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq, θ_sq]
    simp)

private lemma conjKHom_θ : conjKHom d (θ d) = -(θ d) := by
  dsimp only [conjKHom, θ]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma conjKHom_ratCast (q : ℚ) :
    conjKHom d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q :=
  map_ratCast (conjKHom d) q

private lemma conjKHom_inv (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    conjKHom d (conjKHom d z) = z := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjKHom_ratCast, conjKHom_ratCast, conjKHom_θ,
    map_add, map_mul, conjKHom_ratCast, conjKHom_ratCast, map_neg, conjKHom_θ, neg_neg,
    ← eq_reK_add_imK d z]

private noncomputable def conjK :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) ≃ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AlgEquiv.ofAlgHom (conjKHom d) (conjKHom d) (AlgHom.ext (conjKHom_inv d)) (AlgHom.ext (conjKHom_inv d))

private lemma conjK_θ : conjK d (θ d) = -(θ d) := conjKHom_θ d

private lemma conjK_ratCast (q : ℚ) :
    conjK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q :=
  map_ratCast (conjK d) q

private lemma conjK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    conjK d (conjK d z) = z := conjKHom_inv d z

private lemma reK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    reK d (conjK d z) = reK d z := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ, mul_neg, map_add, map_neg]
  have h : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
    rw [Algebra.smul_def]; rfl
  rw [h, map_smul, reK_ratCast, reK_θ]; ring

private lemma imK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    imK d (conjK d z) = -(imK d z) := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ, mul_neg, map_add, map_neg]
  have h : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
    rw [Algebra.smul_def]; rfl
  rw [h, map_smul, imK_ratCast, imK_θ]; ring

private lemma mul_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z * conjK d z = (normK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  apply eq_of_reK_imK d
  · rw [reK_mul, reK_conjK, imK_conjK, reK_ratCast, normK]; ring
  · rw [imK_mul, reK_conjK, imK_conjK, imK_ratCast]; ring

private lemma sub_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z - conjK d z = ((2 * imK d z : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d := by
  apply eq_of_reK_imK d
  · rw [map_sub, reK_conjK, sub_self, reK_mul, reK_ratCast, reK_θ, imK_ratCast]; ring
  · rw [map_sub, imK_conjK, imK_mul, reK_ratCast, imK_θ, imK_ratCast]; ring

private lemma aeval_charPoly (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    Polynomial.aeval z
      (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X + Polynomial.C (normK d z)) = 0 := by
  rw [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_X_pow,
    Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
  change z ^ 2 - ((2 * reK d z : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * z +
    (normK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0
  apply eq_of_reK_imK d
  · rw [map_add, map_sub, pow_two z, reK_mul, reK_mul, reK_ratCast, imK_ratCast, reK_ratCast, map_zero, normK]
    ring
  · rw [map_add, map_sub, pow_two z, imK_mul, imK_mul, reK_ratCast, imK_ratCast, imK_ratCast, map_zero]
    ring

private lemma isIntegral_iff_trace_norm
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    IsIntegral ℤ z ↔ (∃ t : ℤ, (2 * reK d z : ℚ) = (t : ℚ)) ∧ (∃ n : ℤ, normK d z = (n : ℚ)) := by
  constructor
  · intro hz
    by_cases him : imK d z = 0
    · have hz_eq : z = algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) (reK d z) := by
        change z = (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
        conv_lhs => rw [eq_reK_add_imK d z, him]
        simp
      have hq_int : IsIntegral ℤ (reK d z) := by
        rw [hz_eq] at hz
        exact (isIntegral_algebraMap_iff (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))).injective).mp hz
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
      have ha' : (a : ℚ) = reK d z := ha
      refine ⟨⟨2 * a, ?_⟩, ⟨a ^ 2, ?_⟩⟩
      · rw [← ha']; push_cast; rfl
      · simp only [normK, him, ← ha']; push_cast; ring
    · let Q : Polynomial ℚ :=
        Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X + Polynomial.C (normK d z)
      have hQ1_deg : (Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
        calc (Polynomial.C (2 * reK d z) * Polynomial.X).degree
            ≤ (Polynomial.C (2 * reK d z)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by simp
      have hQ_monic : Q.Monic := by
        dsimp only [Q]
        have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).Monic :=
          (Polynomial.monic_X_pow 2).sub_of_left hQ1_deg
        refine h1.add_of_left ?_
        calc (Polynomial.C (normK d z)).degree ≤ 0 := Polynomial.degree_C_le
          _ < (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).degree := by
              rw [Polynomial.degree_sub_eq_left_of_degree_lt hQ1_deg]; simp
      have hQ_deg : Q.natDegree = 2 := by
        dsimp only [Q]
        have hdeg1 : (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · calc (Polynomial.C (2 * reK d z) * Polynomial.X).natDegree
                ≤ (Polynomial.C (2 * reK d z)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
              _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
              _ < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hdeg1
        · rw [hdeg1, Polynomial.natDegree_C]; omega
      have hQ_root : Polynomial.aeval z Q = 0 := aeval_charPoly d z
      have hdvd : minpoly ℚ z ∣ Q := minpoly.dvd ℚ z hQ_root
      have hmin_monic : (minpoly ℚ z).Monic := minpoly.monic hz.tower_top
      have hmin_ne : minpoly ℚ z ≠ 0 := hmin_monic.ne_zero
      have hmin_deg_le : (minpoly ℚ z).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero).trans_eq hQ_deg
      have hmin_deg_ge : 2 ≤ (minpoly ℚ z).natDegree := by
        by_contra hlt
        have hpos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hz.tower_top
        have hdeg1 : (minpoly ℚ z).natDegree = 1 := by omega
        have hlin : minpoly ℚ z = Polynomial.X + Polynomial.C ((minpoly ℚ z).coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · have hc1 : (minpoly ℚ z).coeff 1 = 1 := by
              rw [← hdeg1]; exact hmin_monic.coeff_natDegree
            simp [hc1]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℚ z).natDegree < k + 2)]
            simp [Polynomial.coeff_X]
        have hroot := minpoly.aeval ℚ z
        rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
        have hz_rat : z = ((-((minpoly ℚ z).coeff 0) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
          change z = algebraMap ℚ _ (-((minpoly ℚ z).coeff 0))
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left hroot
        have : imK d z = 0 := by rw [hz_rat, imK_ratCast]
        exact him this
      have hmin_deg : (minpoly ℚ z).natDegree = 2 := le_antisymm hmin_deg_le hmin_deg_ge
      have hmin_eq_Q : minpoly ℚ z = Q := by
        rcases hdvd with ⟨g, hg⟩
        have hg_ne : g ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hg, h0, mul_zero])
        have hg_deg : g.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hg
          rw [hQ_deg, Polynomial.natDegree_mul hmin_ne hg_ne, hmin_deg] at this
          omega
        have hg_lc : g.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hg
          rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hg_one : g = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
          have : g.coeff 0 = 1 := by rw [← hg_deg]; exact hg_lc
          rw [this, map_one]
        rw [hg, hg_one, mul_one]
      have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hz
      rw [hmin_eq_Q] at hmap
      have hc1 : Q.coeff 1 = -(2 * reK d z) := by
        dsimp only [Q]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hc0 : Q.coeff 0 = normK d z := by
        dsimp only [Q]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hm1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hmap
      have hm0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hmap
      rw [hc1, Polynomial.coeff_map] at hm1
      rw [hc0, Polynomial.coeff_map] at hm0
      refine ⟨⟨-((minpoly ℤ z).coeff 1), ?_⟩, ⟨(minpoly ℤ z).coeff 0, ?_⟩⟩
      · push_cast; linarith [show -(2 * reK d z) = (((minpoly ℤ z).coeff 1 : ℤ) : ℚ) from hm1]
      · exact hm0
  · rintro ⟨⟨t, ht⟩, ⟨n, hn⟩⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, ?_, ?_⟩
    · have h1deg : (Polynomial.C t * Polynomial.X : Polynomial ℤ).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
        calc (Polynomial.C t * Polynomial.X).degree
            ≤ (Polynomial.C t).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
      have h1 : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left h1deg
      refine h1.add_of_left ?_
      calc (Polynomial.C n).degree ≤ 0 := Polynomial.degree_C_le
        _ < (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt h1deg]; simp
    · have h0 := aeval_charPoly d z
      rw [ht, hn] at h0
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_X_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at h0
      simpa using h0

private noncomputable def δ₀ : ℚ := if d % 4 = 1 then 1 else 2

private noncomputable def ωK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  if d % 4 = 1 then ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
    ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d else θ d

private lemma reK_ωK : reK d (ωK d) = if d % 4 = 1 then (1 / 2 : ℚ) else 0 := by
  dsimp only [ωK]
  split_ifs
  · have h : ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (1 / 2 : ℚ) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [h, map_add, map_smul, reK_ratCast, reK_θ]; ring
  · exact reK_θ d

private lemma imK_ωK : imK d (ωK d) = if d % 4 = 1 then (1 / 2 : ℚ) else 1 := by
  dsimp only [ωK]
  split_ifs
  · have h : ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (1 / 2 : ℚ) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [h, map_add, map_smul, imK_ratCast, imK_θ]; ring
  · exact imK_θ d

private lemma ωK_isIntegral : IsIntegral ℤ (ωK d) := by
  rw [isIntegral_iff_trace_norm d]
  simp only [normK, reK_ωK, imK_ωK]
  split_ifs with h1
  · refine ⟨⟨1, by norm_num⟩, ⟨(1 - d) / 4, ?_⟩⟩
    have hd4 : (4 : ℤ) ∣ 1 - d := by omega
    have hq : (((1 - d) / 4 : ℤ) : ℚ) * 4 = (1 - d : ℚ) := by
      have : ((1 - d) / 4 : ℤ) * 4 = 1 - d := Int.ediv_mul_cancel hd4
      exact_mod_cast this
    linarith
  · refine ⟨⟨0, by norm_num⟩, ⟨-d, by push_cast; ring⟩⟩

private lemma integral_coords_exists (hd_sq : Squarefree d)
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) (hz : IsIntegral ℤ z) :
    ∃ m n : ℤ, z = (m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (n : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d := by
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := (isIntegral_iff_trace_norm d z).mp hz
  have hq2d : (2 * imK d z) ^ 2 * (d : ℚ) = ((p ^ 2 - 4 * r : ℤ) : ℚ) := by
    push_cast
    have hr' : (reK d z) ^ 2 - (d : ℚ) * (imK d z) ^ 2 = (r : ℚ) := hr
    linear_combination -4 * hr' + (2 * reK d z + (p : ℚ)) * hp
  obtain ⟨q, hq⟩ := int_of_rat_sq_mul_squarefree d hd_sq ⟨p ^ 2 - 4 * r, hq2d⟩
  have h4div : (4 : ℤ) ∣ p ^ 2 - d * q ^ 2 := by
    refine ⟨r, ?_⟩
    have h1 : ((p ^ 2 - d * q ^ 2 : ℤ) : ℚ) = ((4 * r : ℤ) : ℚ) := by
      push_cast
      have hq2d' : (2 * imK d z) ^ 2 * (d : ℚ) = (p : ℚ) ^ 2 - 4 * (r : ℚ) := by
        simpa using hq2d
      linear_combination -hq2d' + (d : ℚ) * (2 * imK d z + (q : ℚ)) * hq
    exact Int.cast_injective h1
  by_cases h1 : d % 4 = 1
  · have hpq : (2 : ℤ) ∣ p - q := (mod4_sq_sub p q d h4div).1 h1
    refine ⟨(p - q) / 2, q, ?_⟩
    apply eq_of_reK_imK d
    · have hmul : ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          (q : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : (((p - q) / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((((p - q) / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, reK_ratCast, reK_ωK, if_pos h1, smul_eq_mul]
      have h2 : (((p - q) / 2 : ℤ) : ℚ) * 2 = (p - q : ℚ) := by
        have : ((p - q) / 2 : ℤ) * 2 = p - q := Int.ediv_mul_cancel hpq
        exact_mod_cast this
      linarith
    · have hmul : ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          (q : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : (((p - q) / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((((p - q) / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, imK_ratCast, imK_ωK, if_pos h1, smul_eq_mul]
      linarith
  · have hd_not4 : ¬ ((4 : ℤ) ∣ d) := by
      intro h4
      have hu : IsUnit (2 : ℤ) := hd_sq 2 (by simpa using h4)
      have := Int.isUnit_iff_natAbs_eq.mp hu
      omega
    have hd_mod : d % 4 = 2 ∨ d % 4 = 3 := by omega
    have hpq_even : (2 : ℤ) ∣ p ∧ (2 : ℤ) ∣ q := (mod4_sq_sub p q d h4div).2 hd_mod
    refine ⟨p / 2, q / 2, ?_⟩
    apply eq_of_reK_imK d
    · have hmul : (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          ((q / 2 : ℤ) : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : ((p / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((p / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : ((q / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, reK_ratCast, reK_ωK, if_neg h1, smul_eq_mul]
      have h2 : ((p / 2 : ℤ) : ℚ) * 2 = (p : ℚ) := by
        have : (p / 2 : ℤ) * 2 = p := Int.ediv_mul_cancel hpq_even.1
        exact_mod_cast this
      linarith
    · have hmul : (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          ((q / 2 : ℤ) : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : ((p / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((p / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : ((q / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, imK_ratCast, imK_ωK, if_neg h1, smul_eq_mul]
      have h2 : ((q / 2 : ℤ) : ℚ) * 2 = (q : ℚ) := by
        have : (q / 2 : ℤ) * 2 = q := Int.ediv_mul_cancel hpq_even.2
        exact_mod_cast this
      linarith

private noncomputable def ωOK :
    NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  ⟨ωK d, ωK_isIntegral d⟩

private lemma ok_coe_intCast (k : ℤ) :
    ((k : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))).1) =
      ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  change (k : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
    ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  exact (Rat.cast_intCast k).symm

private lemma ωOK_sq :
    (ωOK d) ^ 2 = (if d % 4 = 1 then (1 : ℤ) else 0) • ωOK d -
      ((if d % 4 = 1 then (1 - d) / 4 else -d : ℤ) :
        NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
  apply Subtype.ext
  split_ifs with h1
  · change (ωK d) ^ 2 = (1 : ℤ) • ωK d - (((1 - d) / 4 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [one_zsmul, ← Rat.cast_intCast ((1 - d) / 4)]
    apply eq_of_reK_imK d
    · rw [pow_two (ωK d), reK_mul, map_sub, reK_ωK, imK_ωK, reK_ratCast]
      simp only [if_pos h1]
      have hd4 : (4 : ℤ) ∣ 1 - d := by omega
      have hq : (((1 - d) / 4 : ℤ) : ℚ) * 4 = (1 - d : ℚ) := by
        have : ((1 - d) / 4 : ℤ) * 4 = 1 - d := Int.ediv_mul_cancel hd4
        exact_mod_cast this
      linarith
    · rw [pow_two (ωK d), imK_mul, map_sub, reK_ωK, imK_ωK, imK_ratCast]
      simp only [if_pos h1]; ring
  · change (ωK d) ^ 2 = (0 : ℤ) • ωK d - ((-d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [zero_zsmul, zero_sub, Int.cast_neg, neg_neg]
    dsimp only [ωK]; rw [if_neg h1, θ_sq, Rat.cast_intCast]

private noncomputable def conjOK :
    NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≃+*
      NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  { toFun := fun x => ⟨conjK d x.1, IsIntegral.map (conjK d).toAlgHom x.2⟩
    invFun := fun x => ⟨conjK d x.1, IsIntegral.map (conjK d).toAlgHom x.2⟩
    left_inv := fun x => Subtype.ext (conjK_conjK d x.1)
    right_inv := fun x => Subtype.ext (conjK_conjK d x.1)
    map_mul' := fun x y => Subtype.ext (map_mul (conjK d) x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add (conjK d) x.1 y.1) }

private lemma conjOK_coe (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    ((conjOK d x : NumberField.RingOfIntegers _) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
      conjK d x.1 := rfl

private lemma conjOK_intCast (m : ℤ) :
    conjOK d (m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) = m :=
  map_intCast (conjOK d) m

private lemma ok_decomp_unique (m₁ n₁ m₂ n₂ : ℤ)
    (h : ((m₁ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
          (n₁ : NumberField.RingOfIntegers _) * ωOK d) =
         ((m₂ : NumberField.RingOfIntegers _) + (n₂ : NumberField.RingOfIntegers _) * ωOK d)) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hK : ((m₁ : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (n₁ : ℚ) • ωK d = ((m₂ : ℚ) : AdjoinRoot _) + (n₂ : ℚ) • ωK d := by
    have h1 : (m₁ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
        (n₁ : AdjoinRoot _) * ωK d =
        (m₂ : AdjoinRoot _) + (n₂ : AdjoinRoot _) * ωK d := congrArg Subtype.val h
    have hsm : ∀ k : ℤ, ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
        (k : ℚ) • ωK d := fun k => by rw [Algebra.smul_def]; rfl
    rw [← Rat.cast_intCast m₁, ← Rat.cast_intCast n₁, ← Rat.cast_intCast m₂, ← Rat.cast_intCast n₂,
      hsm n₁, hsm n₂] at h1
    exact h1
  have him := congrArg (imK d) hK
  rw [map_add, map_add, map_smul, map_smul, imK_ratCast, imK_ratCast, imK_ωK, smul_eq_mul, smul_eq_mul] at him
  have hn_q : (n₁ : ℚ) = (n₂ : ℚ) := by
    split_ifs at him <;> linarith
  have hn : n₁ = n₂ := Int.cast_injective hn_q
  subst hn
  have hre := congrArg (reK d) hK
  rw [map_add, map_add, map_smul, reK_ratCast, reK_ratCast, smul_eq_mul] at hre
  have hm_q : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
  exact ⟨Int.cast_injective hm_q, rfl⟩

private noncomputable def coord1 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) : ℤ :=
  (integral_coords_exists d hd_sq x.1 x.2).choose

private noncomputable def coord2 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) : ℤ :=
  (integral_coords_exists d hd_sq x.1 x.2).choose_spec.choose

private lemma ok_eq_coords (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    x = (coord1 d hd_sq x : NumberField.RingOfIntegers _) +
      (coord2 d hd_sq x : NumberField.RingOfIntegers _) * ωOK d := by
  apply Subtype.ext
  exact (integral_coords_exists d hd_sq x.1 x.2).choose_spec.choose_spec

private lemma coords_of_add_mul (hd_sq : Squarefree d) (m n : ℤ) :
    coord1 d hd_sq ((m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
      (n : NumberField.RingOfIntegers _) * ωOK d) = m ∧
    coord2 d hd_sq ((m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
      (n : NumberField.RingOfIntegers _) * ωOK d) = n :=
  ok_decomp_unique d _ _ m n (ok_eq_coords d hd_sq _).symm

private lemma coord1_add (hd_sq : Squarefree d)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord1 d hd_sq (x + y) = coord1 d hd_sq x + coord1 d hd_sq y := by
  have hx := ok_eq_coords d hd_sq x
  have hy := ok_eq_coords d hd_sq y
  have hxy : x + y = ((coord1 d hd_sq x + coord1 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) +
      ((coord2 d hd_sq x + coord2 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx, hy]
    push_cast; ring
  rw [hxy]
  exact (coords_of_add_mul d hd_sq _ _).1

private lemma coord2_add (hd_sq : Squarefree d)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord2 d hd_sq (x + y) = coord2 d hd_sq x + coord2 d hd_sq y := by
  have hx := ok_eq_coords d hd_sq x
  have hy := ok_eq_coords d hd_sq y
  have hxy : x + y = ((coord1 d hd_sq x + coord1 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) +
      ((coord2 d hd_sq x + coord2 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx, hy]
    push_cast; ring
  rw [hxy]
  exact (coords_of_add_mul d hd_sq _ _).2

private lemma coord1_zsmul (hd_sq : Squarefree d) (k : ℤ)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord1 d hd_sq (k • x) = k * coord1 d hd_sq x := by
  have hx := ok_eq_coords d hd_sq x
  have hkx : k • x = ((k * coord1 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) +
      ((k * coord2 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx]
    rw [zsmul_eq_mul]; push_cast; ring
  rw [hkx]
  exact (coords_of_add_mul d hd_sq _ _).1

private lemma coord2_zsmul (hd_sq : Squarefree d) (k : ℤ)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord2 d hd_sq (k • x) = k * coord2 d hd_sq x := by
  have hx := ok_eq_coords d hd_sq x
  have hkx : k • x = ((k * coord1 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) +
      ((k * coord2 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx]
    rw [zsmul_eq_mul]; push_cast; ring
  rw [hkx]
  exact (coords_of_add_mul d hd_sq _ _).2

private lemma sub_conjK_eq_coord2 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    (x.1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) - conjK d x.1 =
      ((coord2 d hd_sq x : ℤ) : AdjoinRoot _) * ((δ₀ d : AdjoinRoot _) * θ d) := by
  have hx : x.1 = ((coord1 d hd_sq x : ℚ) : AdjoinRoot _) + ((coord2 d hd_sq x : ℚ) : AdjoinRoot _) * ωK d := by
    have h1 : x.1 = (coord1 d hd_sq x : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
        (coord2 d hd_sq x : AdjoinRoot _) * ωK d := congrArg Subtype.val (ok_eq_coords d hd_sq x)
    rwa [← Rat.cast_intCast (coord1 d hd_sq x), ← Rat.cast_intCast (coord2 d hd_sq x)] at h1
  have him : imK d x.1 = (coord2 d hd_sq x : ℚ) * imK d (ωK d) := by
    rw [hx]
    have hmul : ((coord2 d hd_sq x : ℚ) : AdjoinRoot _) * ωK d = (coord2 d hd_sq x : ℚ) • ωK d := by
      rw [Algebra.smul_def]; rfl
    rw [hmul, map_add, map_smul, imK_ratCast, smul_eq_mul]; ring
  rw [sub_conjK d x.1, him, imK_ωK]
  dsimp only [δ₀]
  split_ifs
  · push_cast; ring
  · push_cast; ring

private lemma delta0_theta_sq :
    (((δ₀ d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d) ^ 2) =
      ((fundDisc d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  dsimp only [δ₀, fundDisc]
  split_ifs
  · simp [θ_sq]
  · rw [mul_pow, θ_sq]; push_cast; ring

private lemma delta0_theta_ne_zero (hd_sq : Squarefree d) :
    ((δ₀ d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d) ≠ 0 := by
  intro h0
  have hsq := delta0_theta_sq d
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hfd : fundDisc d ≠ 0 := by
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    dsimp only [fundDisc]; split_ifs <;> omega
  have : ((fundDisc d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≠ 0 :=
    Int.cast_ne_zero.mpr hfd
  exact this hsq.symm

private lemma ok_finrank (hd_sq : Squarefree d) :
    Module.finrank ℤ (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) = 2 := by
  let e : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x i => if i = 0 then coord1 d hd_sq x else coord2 d hd_sq x
      invFun := fun v => (v 0 : NumberField.RingOfIntegers _) + (v 1 : NumberField.RingOfIntegers _) * ωOK d
      map_add' := fun x y => by ext i; fin_cases i <;> simp [coord1_add, coord2_add]
      map_smul' := fun k x => by
        ext i; fin_cases i
        · exact coord1_zsmul d hd_sq k x
        · exact coord2_zsmul d hd_sq k x
      left_inv := fun x => (ok_eq_coords d hd_sq x).symm
      right_inv := fun v => by
        ext i; fin_cases i
        · simp [(coords_of_add_mul d hd_sq (v 0) (v 1)).1]
        · simp [(coords_of_add_mul d hd_sq (v 0) (v 1)).2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma instNumberFieldK :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  have : Module.Finite ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
    Module.Finite.of_basis (basisK d)
  exact ⟨⟩

private lemma ideal_eq_of_le_of_absNorm_eq
    {I J : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    (hle : I ≤ J) (hI : I ≠ ⊥) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have := instNumberFieldK d
  have hIpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hcardI : Nat.card (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ I) =
      Ideal.absNorm I := rfl
  have hcardJ : Nat.card (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ J) =
      Ideal.absNorm J := rfl
  have hfinI : Finite (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcardI]; omega)
  have hfinJ : Finite (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcardJ, ← hnorm]; omega)
  let q : (NumberField.RingOfIntegers _ ⧸ I) →+* (NumberField.RingOfIntegers _ ⧸ J) :=
    Ideal.Quotient.factor hle
  have hsurj : Function.Surjective q := Ideal.Quotient.factor_surjective hle
  have hinj : Function.Injective q := by
    let : Fintype (NumberField.RingOfIntegers _ ⧸ I) := Fintype.ofFinite _
    let : Fintype (NumberField.RingOfIntegers _ ⧸ J) := Fintype.ofFinite _
    have hfc : Fintype.card (NumberField.RingOfIntegers _ ⧸ I) =
        Fintype.card (NumberField.RingOfIntegers _ ⧸ J) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardI, hcardJ, hnorm]
    exact (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hfc⟩ |>.1
  apply le_antisymm hle
  intro x hx
  have hq0 : q (Ideal.Quotient.mk I x) = 0 := by
    change Ideal.Quotient.mk J x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hmk0 : Ideal.Quotient.mk I x = 0 := hinj (by rw [hq0, map_zero])
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

private lemma absNorm_map_conjOK
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))) :
    Ideal.absNorm (I.map (conjOK d).toRingHom) = Ideal.absNorm I := by
  have := instNumberFieldK d
  change Nat.card (_ ⧸ I.map (conjOK d).toRingHom) = Nat.card (_ ⧸ I)
  let e : (_ ⧸ I) ≃+* (_ ⧸ I.map (conjOK d).toRingHom) :=
    Ideal.quotientEquiv I (I.map (conjOK d).toRingHom) (conjOK d) rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma mem_map_conjOK_iff
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))
    (y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    y ∈ I.map (conjOK d).toRingHom ↔ conjOK d y ∈ I := by
  constructor
  · intro hy
    have h1 : (conjOK d).symm y ∈ (I.map (conjOK d).toRingHom).map (conjOK d).symm.toRingHom :=
      Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_map] at h1
    have hcomp : (conjOK d).symm.toRingHom.comp (conjOK d).toRingHom = RingHom.id _ :=
      RingHom.ext fun x => (conjOK d).symm_apply_apply x
    rw [hcomp, Ideal.map_id] at h1
    exact h1
  · intro hy
    have h1 := Ideal.mem_map_of_mem (conjOK d).toRingHom hy
    have h2 : (conjOK d).toRingHom (conjOK d y) = y := Subtype.ext (conjK_conjK d y.1)
    rwa [h2] at h1

private lemma exists_hermite_basis (hd_sq : Squarefree d)
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))
    (hI : I ≠ ⊥) :
    ∃ (a₀ b₀ : ℕ) (e₂ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))),
      0 < a₀ ∧ 0 < b₀ ∧
      ((a₀ : ℤ) : NumberField.RingOfIntegers _) ∈ I ∧
      e₂ ∈ I ∧
      coord2 d hd_sq e₂ = (b₀ : ℤ) ∧
      (∀ z ∈ I, ∃ x y : ℤ, z = x • ((a₀ : ℤ) : NumberField.RingOfIntegers _) + y • e₂) ∧
      Ideal.absNorm I = a₀ * b₀ ∧
      I * I.map (conjOK d).toRingHom = Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
  have := instNumberFieldK d
  have hex_a : ∃ a : ℕ, 0 < a ∧ ((a : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
    have hne : ∃ γ ∈ I, γ ≠ 0 := by
      by_contra h
      apply hI
      exact le_antisymm (fun x hx => by
        by_contra hx0
        exact h ⟨x, hx, hx0⟩) bot_le
    obtain ⟨γ, hγI, hγ0⟩ := hne
    have hγc : γ * conjOK d γ ∈ I := I.mul_mem_right _ hγI
    obtain ⟨_, ⟨n, hn⟩⟩ := (isIntegral_iff_trace_norm d γ.1).mp γ.2
    have hmul_eq : γ * conjOK d γ = (n : NumberField.RingOfIntegers _) := by
      apply Subtype.ext
      change γ.1 * conjK d γ.1 = (n : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hn, Rat.cast_intCast]
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hn
      have : γ.1 = 0 := (normK_eq_zero_iff d γ.1).mp (by simpa using hn)
      exact hγ0 (Subtype.ext this)
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
    rw [hmul_eq] at hγc
    rcases Int.natAbs_eq n with h | h
    · rwa [← h]
    · have : ((n.natAbs : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) =
          -(n : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
        have h1 : (n.natAbs : ℤ) = -n := by linarith
        rw [h1, Int.cast_neg]
      rw [this]; exact I.neg_mem hγc
  let a₀ : ℕ := Nat.find hex_a
  have ha₀_pos : 0 < a₀ := (Nat.find_spec hex_a).1
  have ha₀_mem : ((a₀ : ℤ) : NumberField.RingOfIntegers _) ∈ I := (Nat.find_spec hex_a).2
  have ha₀_dvd : ∀ m : ℤ, (m : NumberField.RingOfIntegers _) ∈ I → (a₀ : ℤ) ∣ m := by
    intro m hm
    let r : ℤ := m % (a₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast ha₀_pos.ne')
    have hr_lt : r < (a₀ : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast ha₀_pos)
    have hr_mem : (r : NumberField.RingOfIntegers _) ∈ I := by
      have hdiv : r = m - (a₀ : ℤ) * (m / (a₀ : ℤ)) := by
        have := Int.mul_ediv_add_emod m (a₀ : ℤ); linarith
      rw [hdiv, Int.cast_sub, Int.cast_mul]
      exact I.sub_mem hm (I.mul_mem_right _ ha₀_mem)
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < a₀ := by omega
      have hmem' : ((r.toNat : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
        rwa [Int.toNat_of_nonneg hr_nn]
      exact Nat.find_min hex_a hr_lt_nat ⟨hr_pos, hmem'⟩
    exact Int.dvd_of_emod_eq_zero hr0
  have hex_b : ∃ b : ℕ, 0 < b ∧ ∃ x ∈ I, coord2 d hd_sq x = (b : ℤ) := by
    refine ⟨a₀, ha₀_pos, ((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d, I.mul_mem_right _ ha₀_mem, ?_⟩
    have := (coords_of_add_mul d hd_sq 0 (a₀ : ℤ)).2
    simpa using this
  let b₀ : ℕ := Nat.find hex_b
  have hb₀_pos : 0 < b₀ := (Nat.find_spec hex_b).1
  obtain ⟨e₂, he₂_mem, he₂_c2⟩ := (Nat.find_spec hex_b).2
  have hzsmul_mem : ∀ (k : ℤ) (v : NumberField.RingOfIntegers _), v ∈ I → k • v ∈ I := by
    intro k v hv; rw [zsmul_eq_mul]; exact I.mul_mem_left _ hv
  have hb₀_dvd : ∀ x ∈ I, (b₀ : ℤ) ∣ coord2 d hd_sq x := by
    intro x hx
    let r : ℤ := coord2 d hd_sq x % (b₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hb₀_pos.ne')
    have hr_lt : r < (b₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hb₀_pos)
    let y : NumberField.RingOfIntegers _ := x - (coord2 d hd_sq x / (b₀ : ℤ)) • e₂
    have hy_mem : y ∈ I := I.sub_mem hx (hzsmul_mem _ _ he₂_mem)
    have hy_c2 : coord2 d hd_sq y = r := by
      dsimp only [y, r]
      rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2]
      have := Int.mul_ediv_add_emod (coord2 d hd_sq x) (b₀ : ℤ); linarith
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < b₀ := by omega
      have hc2' : coord2 d hd_sq y = (r.toNat : ℤ) := by rw [hy_c2, Int.toNat_of_nonneg hr_nn]
      exact Nat.find_min hex_b hr_lt_nat ⟨hr_pos, y, hy_mem, hc2'⟩
    exact Int.dvd_of_emod_eq_zero hr0
  have hspan : ∀ z ∈ I, ∃ x y : ℤ, z = x • ((a₀ : ℤ) : NumberField.RingOfIntegers _) + y • e₂ := by
    intro z hz
    obtain ⟨y, hy⟩ := hb₀_dvd z hz
    let w : NumberField.RingOfIntegers _ := z - y • e₂
    have hw_mem : w ∈ I := I.sub_mem hz (hzsmul_mem _ _ he₂_mem)
    have hw_c2 : coord2 d hd_sq w = 0 := by
      dsimp only [w]
      rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2, hy]; ring
    have hw_eq : w = (coord1 d hd_sq w : NumberField.RingOfIntegers _) := by
      have := ok_eq_coords d hd_sq w; rw [hw_c2] at this; simpa using this
    rw [hw_eq] at hw_mem
    obtain ⟨x, hx⟩ := ha₀_dvd (coord1 d hd_sq w) hw_mem
    refine ⟨x, y, ?_⟩
    have : z = w + y • e₂ := by dsimp only [w]; abel
    rw [this, hw_eq, hx, Int.cast_mul, zsmul_eq_mul]; ring
  have habsNorm : Ideal.absNorm I = a₀ * b₀ := by
    change Nat.card (_ ⧸ I) = a₀ * b₀
    let f : Fin a₀ × Fin b₀ → (NumberField.RingOfIntegers _ ⧸ I) := fun p =>
      Ideal.Quotient.mk I (((p.1.1 : ℤ) : NumberField.RingOfIntegers _) +
        ((p.2.1 : ℤ) : NumberField.RingOfIntegers _) * ωOK d)
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ hEq
        dsimp only [f] at hEq
        have hdiff : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : NumberField.RingOfIntegers _) +
            (((s₁ : ℤ) - (s₂ : ℤ) : ℤ) : NumberField.RingOfIntegers _) * ωOK d ∈ I := by
          have hsub := Ideal.Quotient.eq.mp hEq
          convert hsub using 1; push_cast; ring
        have hs_dvd : (b₀ : ℤ) ∣ (s₁ : ℤ) - (s₂ : ℤ) := by
          have := hb₀_dvd _ hdiff
          rwa [(coords_of_add_mul d hd_sq _ _).2] at this
        have hs_eq : s₁ = s₂ := by
          rcases hs_dvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have : (s₁ : ℤ) = (s₂ : ℤ) := by rw [hk0, mul_zero] at hk; linarith
          exact Int.ofNat.inj this
        subst hs_eq
        simp only [sub_self, Int.cast_zero, zero_mul, add_zero] at hdiff
        have hr_dvd : (a₀ : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := ha₀_dvd _ hdiff
        have hr_eq : r₁ = r₂ := by
          rcases hr_dvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have : (r₁ : ℤ) = (r₂ : ℤ) := by rw [hk0, mul_zero] at hk; linarith
          exact Int.ofNat.inj this
        subst hr_eq; rfl
      · intro q
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        let s : ℤ := coord2 d hd_sq z % (b₀ : ℤ)
        have hs_nn : 0 ≤ s := Int.emod_nonneg _ (by exact_mod_cast hb₀_pos.ne')
        have hs_lt : s < (b₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hb₀_pos)
        let z₁ : NumberField.RingOfIntegers _ := z - (coord2 d hd_sq z / (b₀ : ℤ)) • e₂
        have hz₁_c2 : coord2 d hd_sq z₁ = s := by
          dsimp only [z₁, s]
          rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2]
          have := Int.mul_ediv_add_emod (coord2 d hd_sq z) (b₀ : ℤ); linarith
        let r : ℤ := coord1 d hd_sq z₁ % (a₀ : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast ha₀_pos.ne')
        have hr_lt : r < (a₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast ha₀_pos)
        refine ⟨(⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩), ?_⟩
        dsimp only [f]
        rw [Int.toNat_of_nonneg hr_nn, Int.toNat_of_nonneg hs_nn, Ideal.Quotient.eq]
        have hz₁_eq := ok_eq_coords d hd_sq z₁
        rw [hz₁_c2] at hz₁_eq
        have hdiff_eq : ((r : NumberField.RingOfIntegers _) + (s : NumberField.RingOfIntegers _) * ωOK d) - z =
            (-(coord1 d hd_sq z₁ / (a₀ : ℤ))) • ((a₀ : ℤ) : NumberField.RingOfIntegers _) +
            (-(coord2 d hd_sq z / (b₀ : ℤ))) • e₂ := by
          have hz_eq : z = z₁ + (coord2 d hd_sq z / (b₀ : ℤ)) • e₂ := by dsimp only [z₁]; abel
          have hr_eq : r - coord1 d hd_sq z₁ = -(coord1 d hd_sq z₁ / (a₀ : ℤ)) * (a₀ : ℤ) := by
            have := Int.mul_ediv_add_emod (coord1 d hd_sq z₁) (a₀ : ℤ); dsimp only [r]; linarith
          conv_lhs => rw [hz_eq, hz₁_eq]
          rw [zsmul_eq_mul, zsmul_eq_mul]
          have hrc : (r : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) -
              (coord1 d hd_sq z₁ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) =
              (-(coord1 d hd_sq z₁ / (a₀ : ℤ)) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) *
              ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
            exact_mod_cast hr_eq
          linear_combination hrc
        rw [hdiff_eq]
        exact I.add_mem (hzsmul_mem _ _ ha₀_mem) (hzsmul_mem _ _ he₂_mem)
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin a₀), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin b₀), Fintype.card_fin]
  have hb₀_dvd_a₀ : (b₀ : ℤ) ∣ (a₀ : ℤ) := by
    have hmem : ((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d ∈ I := I.mul_mem_right _ ha₀_mem
    have := hb₀_dvd _ hmem
    have hc : coord2 d hd_sq (((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d) = (a₀ : ℤ) := by
      have := (coords_of_add_mul d hd_sq 0 (a₀ : ℤ)).2; simpa using this
    rwa [hc] at this
  have hb₀_dvd_c₁ : (b₀ : ℤ) ∣ coord1 d hd_sq e₂ := by
    have hmem : e₂ * ωOK d ∈ I := I.mul_mem_right _ he₂_mem
    have he₂_eq := ok_eq_coords d hd_sq e₂
    rw [he₂_c2] at he₂_eq
    have hmul : e₂ * ωOK d =
        ((-(b₀ : ℤ) * (if d % 4 = 1 then (1 - d) / 4 else -d) : ℤ) : NumberField.RingOfIntegers _) +
        ((coord1 d hd_sq e₂ + (b₀ : ℤ) * (if d % 4 = 1 then (1 : ℤ) else 0) : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
      conv_lhs => rw [he₂_eq]
      rw [add_mul, mul_assoc, ← pow_two (ωOK d), ωOK_sq d]
      split_ifs <;> simp <;> ring
    have hc2 := hb₀_dvd _ hmem
    rw [hmul, (coords_of_add_mul d hd_sq _ _).2] at hc2
    obtain ⟨k, hk⟩ := hc2
    refine ⟨k - (if d % 4 = 1 then 1 else 0), ?_⟩
    linarith
  obtain ⟨A, hA⟩ := hb₀_dvd_a₀
  obtain ⟨B, hB⟩ := hb₀_dvd_c₁
  have he₂_fac : e₂ = ((b₀ : ℤ) : NumberField.RingOfIntegers _) *
      ((B : NumberField.RingOfIntegers _) + ωOK d) := by
    have := ok_eq_coords d hd_sq e₂
    rw [he₂_c2, hB] at this
    rw [this]; push_cast; ring
  have hA_dvd_norm : (A : ℤ) ∣ coord1 d hd_sq (((B : NumberField.RingOfIntegers _) + ωOK d) *
      conjOK d ((B : NumberField.RingOfIntegers _) + ωOK d)) := by
    let u : NumberField.RingOfIntegers _ := (B : NumberField.RingOfIntegers _) + ωOK d
    have hmem : e₂ * conjOK d u ∈ I := I.mul_mem_right _ he₂_mem
    have hu_norm : ∃ N : ℤ, u * conjOK d u = (N : NumberField.RingOfIntegers _) := by
      obtain ⟨_, ⟨N, hN⟩⟩ := (isIntegral_iff_trace_norm d u.1).mp u.2
      refine ⟨N, Subtype.ext ?_⟩
      change u.1 * conjK d u.1 = (N : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hN, Rat.cast_intCast]
    obtain ⟨N, hN⟩ := hu_norm
    have hN_eq : coord1 d hd_sq (u * conjOK d u) = N := by
      rw [hN]; have := (coords_of_add_mul d hd_sq N 0).1; simpa using this
    rw [hN_eq]
    have hmem2 : (((b₀ : ℤ) * N : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
      have : e₂ * conjOK d u = (((b₀ : ℤ) * N : ℤ) : NumberField.RingOfIntegers _) := by
        rw [he₂_fac, mul_assoc, hN]; push_cast; rfl
      rwa [← this]
    obtain ⟨k, hk⟩ := ha₀_dvd _ hmem2
    rw [hA] at hk
    have hb0_ne : (b₀ : ℤ) ≠ 0 := by exact_mod_cast hb₀_pos.ne'
    exact ⟨k, mul_left_cancel₀ hb0_ne (by linarith)⟩
  have hprod_le : I * I.map (conjOK d).toRingHom ≤ Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
    rw [Ideal.mul_le]
    intro r hr s hs
    have ht_mem : conjOK d s ∈ I := (mem_map_conjOK_iff d I s).mp hs
    have hs_eq : conjOK d (conjOK d s) = s := Subtype.ext (conjK_conjK d s.1)
    rw [← hs_eq]
    obtain ⟨x₁, y₁, rfl⟩ := hspan r hr
    obtain ⟨x₂, y₂, hts⟩ := hspan (conjOK d s) ht_mem
    rw [hts, Ideal.mem_span_singleton]
    let u : NumberField.RingOfIntegers _ := (B : NumberField.RingOfIntegers _) + ωOK d
    obtain ⟨_, ⟨N, hN⟩⟩ := (isIntegral_iff_trace_norm d u.1).mp u.2
    have huN : u * conjOK d u = (N : NumberField.RingOfIntegers _) := by
      apply Subtype.ext
      change u.1 * conjK d u.1 = (N : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hN, Rat.cast_intCast]
    have hA_dvd_N : (A : ℤ) ∣ N := by
      have h1 : coord1 d hd_sq (u * conjOK d u) = N := by
        rw [huN]; have := (coords_of_add_mul d hd_sq N 0).1; simpa using this
      rwa [h1] at hA_dvd_norm
    obtain ⟨C, hC⟩ := hA_dvd_N
    refine ⟨((x₁ * x₂ * A : ℤ) : NumberField.RingOfIntegers _) +
        ((x₁ * y₂ : ℤ) : NumberField.RingOfIntegers _) * conjOK d u +
        ((y₁ * x₂ : ℤ) : NumberField.RingOfIntegers _) * u +
        ((y₁ * y₂ * C : ℤ) : NumberField.RingOfIntegers _), ?_⟩
    let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    have ha0_eq : ((a₀ : ℤ) : OK) = ((b₀ : ℤ) : OK) * (A : OK) := by
      rw [hA, Int.cast_mul]
    have hab_eq : ((a₀ * b₀ : ℕ) : OK) = ((b₀ : ℤ) : OK) ^ 2 * (A : OK) := by
      have h1 : ((a₀ * b₀ : ℕ) : ℤ) = (b₀ : ℤ) ^ 2 * A := by push_cast; rw [hA]; ring
      rw [← Int.cast_natCast (a₀ * b₀), h1]; push_cast; ring
    have hconj_a : conjOK d ((a₀ : ℤ) : OK) = ((a₀ : ℤ) : OK) := conjOK_intCast d _
    have hconj_b : conjOK d ((b₀ : ℤ) : OK) = ((b₀ : ℤ) : OK) := conjOK_intCast d _
    have hconj_e2 : conjOK d e₂ = ((b₀ : ℤ) : OK) * conjOK d u := by
      rw [he₂_fac, map_mul, hconj_b]
    have hN_cast : (N : OK) = (A : OK) * (C : OK) := by
      rw [hC, Int.cast_mul]
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
      hconj_a, hconj_e2, he₂_fac, ha0_eq, hab_eq]
    push_cast
    linear_combination (((y₁ : OK) * (y₂ : OK)) * ((b₀ : OK) ^ 2)) * (huN.trans hN_cast)
  have hprod_eq : I * I.map (conjOK d).toRingHom =
      Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
    apply ideal_eq_of_le_of_absNorm_eq d hprod_le
    · intro hbot
      rcases mul_eq_zero.mp hbot with h1 | h2
      · exact hI h1
      · have hnorm0 := congrArg Ideal.absNorm h2
        rw [absNorm_map_conjOK, habsNorm, map_zero] at hnorm0
        nlinarith
    · rw [map_mul, absNorm_map_conjOK, habsNorm, Ideal.absNorm_span_natCast, ok_finrank d hd_sq]
      ring
  exact ⟨a₀, b₀, e₂, ha₀_pos, hb₀_pos, ha₀_mem, he₂_mem, he₂_c2, hspan, habsNorm, hprod_eq⟩

private lemma ideal_cube_inj
    {I J : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    (h : I ^ 3 = J ^ 3) : I = J := by
  have := instNumberFieldK d
  have h1 : I ∣ J := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp ⟨1, by rw [h, mul_one]⟩
  have h2 : J ∣ I := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp ⟨1, by rw [h, mul_one]⟩
  exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)

private lemma normK_sq_of_cube_principal
    {I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hprod : I * I.map (conjOK d).toRingHom = Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)})
    {α : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (hcube : I ^ 3 = Ideal.span {α}) :
    (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6 := by
  have := instNumberFieldK d
  obtain ⟨_, ⟨Nα, hNα⟩⟩ := (isIntegral_iff_trace_norm d α.1).mp α.2
  have hα_mul : α * conjOK d α = (Nα : NumberField.RingOfIntegers _) := by
    apply Subtype.ext
    change α.1 * conjK d α.1 = (Nα : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [mul_conjK, hNα, Rat.cast_intCast]
  have hmap_cube : (I.map (conjOK d).toRingHom) ^ 3 = Ideal.span {conjOK d α} := by
    rw [← Ideal.map_pow, hcube, Ideal.map_span, Set.image_singleton]; rfl
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  have hspan_eq : Ideal.span {(Nα : OK)} = Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
    calc Ideal.span {(Nα : OK)}
        = Ideal.span {α * conjOK d α} := by rw [hα_mul]
      _ = Ideal.span {α} * Ideal.span {conjOK d α} := (Ideal.span_singleton_mul_span_singleton α (conjOK d α)).symm
      _ = I ^ 3 * (I.map (conjOK d).toRingHom) ^ 3 := by rw [← hcube, ← hmap_cube]
      _ = (I * I.map (conjOK d).toRingHom) ^ 3 := (mul_pow _ _ 3).symm
      _ = Ideal.span {((a₀ * b₀ : ℕ) : OK)} ^ 3 := by rw [hprod]
      _ = Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
          rw [Ideal.span_singleton_pow, Nat.cast_pow]
  have hmem1 : (Nα : OK) ∈ Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
    rw [← hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  have hmem2 : (((a₀ * b₀) ^ 3 : ℕ) : OK) ∈ Ideal.span {(Nα : OK)} := by
    rw [hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem2
  have huv1 : u * v = 1 := by
    have hmul : (((a₀ * b₀) ^ 3 : ℕ) : OK) * (u * v) = (((a₀ * b₀) ^ 3 : ℕ) : OK) * 1 := by
      calc (((a₀ * b₀) ^ 3 : ℕ) : OK) * (u * v)
          = ((((a₀ * b₀) ^ 3 : ℕ) : OK) * u) * v := by ring
        _ = (Nα : OK) * v := by rw [← hu]
        _ = (((a₀ * b₀) ^ 3 : ℕ) : OK) := hv.symm
        _ = (((a₀ * b₀) ^ 3 : ℕ) : OK) * 1 := (mul_one _).symm
    have hne : (((a₀ * b₀) ^ 3 : ℕ) : OK) ≠ 0 := by
      have hpos : 0 < (a₀ * b₀) ^ 3 := pow_pos (Nat.mul_pos ha₀ hb₀) 3
      exact Nat.cast_ne_zero.mpr hpos.ne'
    exact mul_left_cancel₀ hne hmul
  have hu_norm_int : ∃ nu : ℤ, normK d u.1 = (nu : ℚ) := (isIntegral_iff_trace_norm d u.1).mp u.2 |>.2
  have hv_norm_int : ∃ nv : ℤ, normK d v.1 = (nv : ℚ) := (isIntegral_iff_trace_norm d v.1).mp v.2 |>.2
  obtain ⟨nu, hnu⟩ := hu_norm_int
  obtain ⟨nv, hnv⟩ := hv_norm_int
  have hnunv : nu * nv = 1 := by
    have h1 : normK d (u.1 * v.1) = 1 := by
      have h2 : u.1 * v.1 = 1 := congrArg Subtype.val huv1
      rw [h2]; exact by simpa using normK_ratCast d 1
    rw [normK_mul, hnu, hnv] at h1
    exact Int.cast_injective (show ((nu * nv : ℤ) : ℚ) = ((1 : ℤ) : ℚ) by push_cast; exact h1)
  have hnu_sq : (nu : ℚ) = 1 ∨ (nu : ℚ) = -1 := by
    have : nu = 1 ∨ nu = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hnunv
    rcases this with rfl | rfl <;> [left; right] <;> norm_num
  have huK : ((Nα : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
      ((((a₀ * b₀) ^ 3 : ℕ) : ℚ) : AdjoinRoot _) * u.1 := by
    have h1 : (Nα : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
        ((((a₀ * b₀) ^ 3 : ℕ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * u.1 :=
      congrArg Subtype.val hu
    rwa [← Rat.cast_intCast Nα, ← Rat.cast_natCast ((a₀ * b₀) ^ 3)] at h1
  have hnorm_eq := congrArg (normK d) huK
  rw [normK_ratCast, normK_mul, normK_ratCast, hnu] at hnorm_eq
  rw [hNα]
  rcases hnu_sq with h1 | hm1
  · rw [h1, mul_one] at hnorm_eq; push_cast at hnorm_eq ⊢; linarith
  · rw [hm1] at hnorm_eq
    have hpos : (0 : ℚ) < (((a₀ * b₀) ^ 3 : ℕ) : ℚ) ^ 2 := by
      have : 0 < (a₀ * b₀) ^ 3 := pow_pos (Nat.mul_pos ha₀ hb₀) 3
      positivity
    nlinarith

private lemma rat_linear_norm_isometry
    (L : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    (lam : ℚ) (hlam : lam ≠ 0)
    (hnorm : ∀ z, normK d (L z) = lam * normK d z) :
    ∃ γ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)), γ ≠ 0 ∧
      ((∀ z, L z = γ * z) ∨ (∀ z, L z = γ * conjK d z)) := by
  let γ := L 1
  have hγ_norm : normK d γ = lam := by
    have := hnorm 1
    have h1 : normK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
      simpa using normK_ratCast d 1
    rw [h1, mul_one] at this; exact this
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0] at hγ_norm; simp [normK] at hγ_norm; exact hlam hγ_norm.symm
  let w := γ⁻¹ * L (θ d)
  have hw_norm : normK d w = -(d : ℚ) := by
    have h1 : normK d (γ * w) = normK d (L (θ d)) := by
      congr 1; simp [w, mul_inv_cancel_left₀ hγ_ne]
    rw [normK_mul, hγ_norm, hnorm (θ d)] at h1
    have hθn : normK d (θ d) = -(d : ℚ) := by simp [normK, reK_θ, imK_θ]
    rw [hθn] at h1
    exact mul_left_cancel₀ hlam h1
  have hw1_norm : normK d (1 + w) = 1 - (d : ℚ) := by
    have h1 : normK d (γ * (1 + w)) = normK d (L (1 + θ d)) := by
      congr 1; rw [map_add, mul_add, mul_one]; simp only [w, mul_inv_cancel_left₀ hγ_ne]; rfl
    rw [normK_mul, hγ_norm, hnorm (1 + θ d)] at h1
    have hθ1 : normK d (1 + θ d) = 1 - (d : ℚ) := by
      simp only [normK, map_add, reK_θ, imK_θ]
      have hr1 : reK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
        simpa using reK_ratCast d 1
      have hi1 : imK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
        simpa using imK_ratCast d 1
      rw [hr1, hi1]; ring
    rw [hθ1] at h1
    exact mul_left_cancel₀ hlam h1
  have hw_re : reK d w = 0 := by
    have hexp : normK d (1 + w) = 1 + 2 * reK d w + normK d w := by
      simp only [normK, map_add]
      have hr1 : reK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
        simpa using reK_ratCast d 1
      have hi1 : imK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
        simpa using imK_ratCast d 1
      rw [hr1, hi1]; ring
    linarith
  have hd_ne : (d : ℚ) ≠ 0 := by
    intro h0; exact d_not_rat_sq d 0 (by simpa using h0.symm)
  have hw_im_sq : (imK d w) ^ 2 = 1 := by
    dsimp only [normK] at hw_norm
    rw [hw_re] at hw_norm
    have : (d : ℚ) * ((imK d w) ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hd_ne
    · linarith
  have hw_im : imK d w = 1 ∨ imK d w = -1 := sq_eq_one_iff.mp hw_im_sq
  refine ⟨γ, hγ_ne, ?_⟩
  rcases hw_im with h1 | hm1
  · left
    have hw_eq : w = θ d := eq_of_reK_imK d (by rw [hw_re, reK_θ]) (by rw [h1, imK_θ])
    have hLθ : L (θ d) = γ * θ d := by
      conv_rhs => rw [← hw_eq]
      simp [w, mul_inv_cancel_left₀ hγ_ne]
    intro z
    conv_lhs => rw [eq_reK_add_imK d z]
    have hq1 : (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = (reK d z) • (1 : AdjoinRoot _) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have hq2 : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [hq1, hq2, map_add, map_smul, map_smul, hLθ]
    conv_rhs => rw [eq_reK_add_imK d z]
    simp only [Algebra.smul_def]; change (reK d z : AdjoinRoot _) * γ + (imK d z : AdjoinRoot _) * (γ * θ d) = _
    ring
  · right
    have hw_eq : w = -(θ d) := eq_of_reK_imK d (by rw [hw_re, map_neg, reK_θ, neg_zero]) (by rw [hm1, map_neg, imK_θ])
    have hLθ : L (θ d) = γ * -(θ d) := by
      conv_rhs => rw [← hw_eq]
      simp [w, mul_inv_cancel_left₀ hγ_ne]
    intro z
    conv_lhs => rw [eq_reK_add_imK d z]
    have hq1 : (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = (reK d z) • (1 : AdjoinRoot _) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have hq2 : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [hq1, hq2, map_add, map_smul, map_smul, hLθ]
    conv_rhs => rw [eq_reK_add_imK d z, map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ]
    simp only [Algebra.smul_def]; change (reK d z : AdjoinRoot _) * γ + (imK d z : AdjoinRoot _) * (γ * -(θ d)) = _
    ring

private lemma exists_int_mul_mem_ok (γ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * γ) := by
  let a := reK d γ
  let b := imK d γ
  let m : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have hm_ne : m ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.den_ne_zero) (Nat.cast_ne_zero.mpr b.den_ne_zero)
  refine ⟨m, hm_ne, ?_⟩
  rw [isIntegral_iff_trace_norm d]
  have hm_eq : (m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * γ = (m : ℚ) • γ := by
    rw [Algebra.smul_def]; simp
  have hre : reK d ((m : AdjoinRoot _) * γ) = ((a.num * (b.den : ℤ) : ℤ) : ℚ) := by
    rw [hm_eq, map_smul, smul_eq_mul]
    dsimp only [m, a]
    push_cast
    have ha := a.mul_den_eq_num
    linear_combination (b.den : ℚ) * ha
  have him : imK d ((m : AdjoinRoot _) * γ) = (((a.den : ℤ) * b.num : ℤ) : ℚ) := by
    rw [hm_eq, map_smul, smul_eq_mul]
    dsimp only [m, b]
    push_cast
    have hb := b.mul_den_eq_num
    linear_combination (a.den : ℚ) * hb
  refine ⟨⟨2 * (a.num * (b.den : ℤ)), by rw [hre]; push_cast; ring⟩,
    ⟨(a.num * (b.den : ℤ)) ^ 2 - d * ((a.den : ℤ) * b.num) ^ 2, ?_⟩⟩
  dsimp only [normK]; rw [hre, him]; push_cast; ring

private lemma ok_zsmul_add_coe (a b : ℤ)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    (a • x + b • y).1 = (a : ℚ) • x.1 + (b : ℚ) • y.1 := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  change (a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * x.1 +
    (b : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * y.1 =
    (a : ℚ) • x.1 + (b : ℚ) • y.1
  rw [Algebra.smul_def, Algebra.smul_def]
  change (a : AdjoinRoot _) * x.1 + (b : AdjoinRoot _) * y.1 =
    ((a : ℚ) : AdjoinRoot _) * x.1 + ((b : ℚ) : AdjoinRoot _) * y.1
  rw [Rat.cast_intCast, Rat.cast_intCast]

private lemma cubic_irred_of_ideal (hd_sq : Squarefree d)
    (I : (Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))⁰)
    (hI_ne1 : ClassGroup.mk0 I ≠ 1)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {e₂ α w₀ w₁ w₂ w₃ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (ha₀_mem : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∈ I.1)
    (he₂_mem : e₂ ∈ I.1) (he₂_c2 : coord2 d hd_sq e₂ = (b₀ : ℤ))
    (hI3_span : I.1 ^ 3 = Ideal.span {α})
    (hw₀ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 3 = α * w₀)
    (hw₁ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 2 * e₂ = α * w₁)
    (hw₂ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * e₂ ^ 2 = α * w₂)
    (hw₃ : e₂ ^ 3 = α * w₃) :
    cubicIrred (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃) := by
  have := instNumberFieldK d
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  let e₁ : OK := ((a₀ : ℤ) : OK)
  intro u v huv hzero
  let z : OK := u • e₁ + v • e₂
  have hz_mem : z ∈ I.1 :=
    I.1.add_mem (by rw [zsmul_eq_mul]; exact I.1.mul_mem_left _ ha₀_mem)
      (by rw [zsmul_eq_mul]; exact I.1.mul_mem_left _ he₂_mem)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hc2 := congrArg (coord2 d hd_sq) h0
    rw [coord2_add, coord2_zsmul, coord2_zsmul, he₂_c2] at hc2
    have he1_c2 : coord2 d hd_sq e₁ = 0 := by
      have := (coords_of_add_mul d hd_sq (a₀ : ℤ) 0).2; simpa [e₁] using this
    have h0_c2 : coord2 d hd_sq 0 = 0 := by
      have := (coords_of_add_mul d hd_sq 0 0).2; simpa using this
    rw [he1_c2, h0_c2] at hc2
    have hv0 : v = 0 := by
      have : v * (b₀ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with hv | hb
      · exact hv
      · omega
    subst hv0
    dsimp only [z] at h0
    rw [zero_zsmul, add_zero] at h0
    have hc1 := congrArg (coord1 d hd_sq) h0
    rw [coord1_zsmul] at hc1
    have he1_c1 : coord1 d hd_sq e₁ = (a₀ : ℤ) := by
      have := (coords_of_add_mul d hd_sq (a₀ : ℤ) 0).1; simpa [e₁] using this
    have h0_c1 : coord1 d hd_sq 0 = 0 := by
      have := (coords_of_add_mul d hd_sq 0 0).1; simpa using this
    rw [he1_c1, h0_c1] at hc1
    have hu0 : u = 0 := by
      rcases mul_eq_zero.mp hc1 with hu | ha
      · exact hu
      · omega
    rcases huv with hu | hv
    · exact hu hu0
    · exact hv rfl
  let w : OK := (u ^ 3) • w₀ + (3 * u ^ 2 * v) • w₁ + (3 * u * v ^ 2) • w₂ + (v ^ 3) • w₃
  have hz3 : z ^ 3 = α * w := by
    dsimp only [z, w]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (u : OK) ^ 3 * hw₀ +
      3 * (u : OK) ^ 2 * (v : OK) * hw₁ +
      3 * (u : OK) * (v : OK) ^ 2 * hw₂ +
      (v : OK) ^ 3 * hw₃
  have hw_c2 : coord2 d hd_sq w = 0 := by
    dsimp only [w]
    rw [coord2_add, coord2_add, coord2_add, coord2_zsmul, coord2_zsmul, coord2_zsmul, coord2_zsmul]
    dsimp only [cubicEval] at hzero
    linarith
  let m : ℤ := coord1 d hd_sq w
  have hw_eq : w = (m : OK) := by
    have := ok_eq_coords d hd_sq w; rw [hw_c2] at this; simpa [m] using this
  have hspan_z_le : Ideal.span {z} ≤ I.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem)
  obtain ⟨J, hJ_eq⟩ := Ideal.dvd_iff_le.mpr hspan_z_le
  have hJ_ne : J ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mul_bot] at hJ_eq
    exact hz_ne (Ideal.span_singleton_eq_bot.mp hJ_eq)
  have hJ3_eq : J ^ 3 = Ideal.span {(m : OK)} := by
    have h1 : I.1 ^ 3 * J ^ 3 = I.1 ^ 3 * Ideal.span {(m : OK)} := by
      calc I.1 ^ 3 * J ^ 3
          = (I.1 * J) ^ 3 := (mul_pow _ _ 3).symm
        _ = Ideal.span {z} ^ 3 := by rw [← hJ_eq]
        _ = Ideal.span {z ^ 3} := Ideal.span_singleton_pow z 3
        _ = Ideal.span {α * (m : OK)} := by rw [hz3, hw_eq]
        _ = Ideal.span {α} * Ideal.span {(m : OK)} :=
            (Ideal.span_singleton_mul_span_singleton _ _).symm
        _ = I.1 ^ 3 * Ideal.span {(m : OK)} := by rw [← hI3_span]
    exact mul_left_cancel₀ (pow_ne_zero 3 hI_ne) h1
  have hJ_conj_cube : (J.map (conjOK d).toRingHom) ^ 3 = J ^ 3 := by
    rw [← Ideal.map_pow, hJ3_eq, Ideal.map_span, Set.image_singleton]
    change Ideal.span {conjOK d (m : OK)} = _
    rw [conjOK_intCast]
  have hJ_conj : J.map (conjOK d).toRingHom = J := ideal_cube_inj d hJ_conj_cube
  obtain ⟨aj, bj, _, _, _, _, _, _, _, _, hJ_prod⟩ := exists_hermite_basis d hd_sq J hJ_ne
  rw [hJ_conj, ← pow_two J] at hJ_prod
  let J0 : (Ideal OK)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
  have hj2 : ClassGroup.mk0 J0 ^ 2 = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact ⟨((aj * bj : ℕ) : OK), hJ_prod⟩
  have hj3 : ClassGroup.mk0 J0 ^ 3 = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact ⟨(m : OK), hJ3_eq⟩
  have hj1 : ClassGroup.mk0 J0 = 1 := by
    calc ClassGroup.mk0 J0
        = ClassGroup.mk0 J0 ^ 3 * (ClassGroup.mk0 J0 ^ 2)⁻¹ := by group
      _ = 1 * 1⁻¹ := by rw [hj3, hj2]
      _ = 1 := by group
  have hIJ1 : ClassGroup.mk0 (I * J0) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨z, hJ_eq.symm⟩
  rw [map_mul, hj1, mul_one] at hIJ1
  exact hI_ne1 hIJ1

private lemma cubic_disc_hess_of_ideal (hd_sq : Squarefree d)
    {a₀ b₀ : ℕ}
    {e₂ α w₀ w₁ w₂ w₃ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (he₂_c2 : coord2 d hd_sq e₂ = (b₀ : ℤ))
    (hα_norm_ne : normK d α.1 ≠ 0)
    (hnorm_sq : (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6)
    (hw₀ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 3 = α * w₀)
    (hw₁ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 2 * e₂ = α * w₁)
    (hw₂ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * e₂ ^ 2 = α * w₂)
    (hw₃ : e₂ ^ 3 = α * w₃) :
    let f : ℤ × ℤ × ℤ × ℤ :=
      (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃)
    cubicDisc f = -27 * fundDisc d ∧
    ∀ u v : ℤ, (hessEval f u v : ℚ) * normK d α.1 =
      9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 *
        normK d ((u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂).1) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let OK := NumberField.RingOfIntegers K
  let e₁ : OK := ((a₀ : ℤ) : OK)
  let f : ℤ × ℤ × ℤ × ℤ :=
    (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃)
  let u₁ : K := e₁.1
  let u₂ : K := e₂.1
  let v₁ : K := conjK d u₁
  let v₂ : K := conjK d u₂
  let AK : K := α.1
  let BK : K := conjK d AK
  let S : K := (δ₀ d : K) * θ d
  have hS_ne : S ≠ 0 := delta0_theta_ne_zero d hd_sq
  have hS_sq : S ^ 2 = ((fundDisc d : ℤ) : K) := delta0_theta_sq d
  have hAB_eq : AK * BK = (normK d α.1 : K) := mul_conjK d α.1
  have hAB_ne : AK * BK ≠ 0 := by rw [hAB_eq]; exact Rat.cast_ne_zero.mpr hα_norm_ne
  have hdet : u₁ * v₂ - v₁ * u₂ = -(((a₀ * b₀ : ℕ) : K) * S) := by
    have hu1_eq : u₁ = ((a₀ : ℤ) : K) := rfl
    have hv1_eq : v₁ = ((a₀ : ℤ) : K) := by
      dsimp only [v₁]; rw [hu1_eq]; exact map_intCast (conjK d) (a₀ : ℤ)
    have hu2_sub : u₂ - v₂ = ((b₀ : ℤ) : K) * S := by
      have := sub_conjK_eq_coord2 d hd_sq e₂
      rwa [he₂_c2] at this
    rw [hu1_eq, hv1_eq]
    have : ((a₀ : ℤ) : K) * v₂ - ((a₀ : ℤ) : K) * u₂ = -(((a₀ : ℤ) : K) * (u₂ - v₂)) := by ring
    rw [this, hu2_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]; ring
  have ha'_eq : BK * u₁ ^ 3 - AK * v₁ ^ 3 = (AK * BK) * S * (f.1 : K) := by
    have hw0K : u₁ ^ 3 = AK * w₀.1 := congrArg Subtype.val hw₀
    have hv0K : v₁ ^ 3 = BK * conjK d w₀.1 := by
      dsimp only [v₁, BK]; rw [← map_pow, hw0K, map_mul]
    rw [hw0K, hv0K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₀
    change _ = (AK * BK) * S * ((coord2 d hd_sq w₀ : ℤ) : K)
    linear_combination (AK * BK) * hsub
  have hb'_eq : 3 * (BK * u₁ ^ 2 * u₂ - AK * v₁ ^ 2 * v₂) = (AK * BK) * S * (f.2.1 : K) := by
    have hw1K : u₁ ^ 2 * u₂ = AK * w₁.1 := congrArg Subtype.val hw₁
    have hv1K : v₁ ^ 2 * v₂ = BK * conjK d w₁.1 := by
      dsimp only [v₁, v₂, BK]; rw [← map_pow, ← map_mul, hw1K, map_mul]
    have h1 : BK * u₁ ^ 2 * u₂ = BK * (u₁ ^ 2 * u₂) := by ring
    have h2 : AK * v₁ ^ 2 * v₂ = AK * (v₁ ^ 2 * v₂) := by ring
    rw [h1, h2, hw1K, hv1K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₁
    change _ = (AK * BK) * S * (((3 * coord2 d hd_sq w₁ : ℤ) : K))
    rw [Int.cast_mul, Int.cast_ofNat]
    linear_combination 3 * (AK * BK) * hsub
  have hc'_eq : 3 * (BK * u₁ * u₂ ^ 2 - AK * v₁ * v₂ ^ 2) = (AK * BK) * S * (f.2.2.1 : K) := by
    have hw2K : u₁ * u₂ ^ 2 = AK * w₂.1 := congrArg Subtype.val hw₂
    have hv2K : v₁ * v₂ ^ 2 = BK * conjK d w₂.1 := by
      dsimp only [v₁, v₂, BK]; rw [← map_pow, ← map_mul, hw2K, map_mul]
    have h1 : BK * u₁ * u₂ ^ 2 = BK * (u₁ * u₂ ^ 2) := by ring
    have h2 : AK * v₁ * v₂ ^ 2 = AK * (v₁ * v₂ ^ 2) := by ring
    rw [h1, h2, hw2K, hv2K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₂
    change _ = (AK * BK) * S * (((3 * coord2 d hd_sq w₂ : ℤ) : K))
    rw [Int.cast_mul, Int.cast_ofNat]
    linear_combination 3 * (AK * BK) * hsub
  have hd'_eq : BK * u₂ ^ 3 - AK * v₂ ^ 3 = (AK * BK) * S * (f.2.2.2 : K) := by
    have hw3K : u₂ ^ 3 = AK * w₃.1 := congrArg Subtype.val hw₃
    have hv3K : v₂ ^ 3 = BK * conjK d w₃.1 := by
      dsimp only [v₂, BK]; rw [← map_pow, hw3K, map_mul]
    rw [hw3K, hv3K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₃
    change _ = (AK * BK) * S * ((coord2 d hd_sq w₃ : ℤ) : K)
    linear_combination (AK * BK) * hsub
  constructor
  · have hrid := ring_disc_identity AK BK u₁ u₂ v₁ v₂
    dsimp only at hrid
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq, hdet] at hrid
    have hAB2 : (AK * BK) ^ 2 = ((a₀ * b₀ : ℕ) : K) ^ 6 := by
      rw [hAB_eq]
      have h1 := congrArg (fun q : ℚ => (q : K)) hnorm_sq
      rw [Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast] at h1
      exact h1
    have hlhs : ((AK * BK) * S) ^ 4 * (cubicDisc f : K) =
        ((AK * BK) * S) ^ 4 * ((-27 * fundDisc d : ℤ) : K) := by
      have h1 : ((AK * BK) * S) ^ 4 * (cubicDisc f : K) =
          -27 * AK ^ 2 * BK ^ 2 * (-(((a₀ * b₀ : ℕ) : K) * S)) ^ 6 := by
        have hcd : (cubicDisc f : K) =
            (f.2.1 : K) ^ 2 * (f.2.2.1 : K) ^ 2 - 4 * (f.1 : K) * (f.2.2.1 : K) ^ 3 -
            4 * (f.2.1 : K) ^ 3 * (f.2.2.2 : K) - 27 * (f.1 : K) ^ 2 * (f.2.2.2 : K) ^ 2 +
            18 * (f.1 : K) * (f.2.1 : K) * (f.2.2.1 : K) * (f.2.2.2 : K) := by
          dsimp only [cubicDisc]; push_cast; rfl
        rw [hcd]
        linear_combination hrid
      rw [h1]
      have h2 : (-(((a₀ * b₀ : ℕ) : K) * S)) ^ 6 = ((a₀ * b₀ : ℕ) : K) ^ 6 * (S ^ 2) * S ^ 4 := by ring
      rw [h2, ← hAB2, hS_sq, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      ring
    have hfac_ne : ((AK * BK) * S) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero hAB_ne hS_ne)
    have hcast_eq : (cubicDisc f : K) = ((-27 * fundDisc d : ℤ) : K) :=
      mul_left_cancel₀ hfac_ne hlhs
    exact Int.cast_injective hcast_eq
  · have hP := ring_hessP_identity AK BK u₁ u₂ v₁ v₂
    have hQ := ring_hessQ_identity AK BK u₁ u₂ v₁ v₂
    have hR := ring_hessR_identity AK BK u₁ u₂ v₁ v₂
    dsimp only at hP hQ hR
    rw [ha'_eq, hb'_eq, hc'_eq, hdet] at hP
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq, hdet] at hQ
    rw [hb'_eq, hc'_eq, hd'_eq, hdet] at hR
    intro u v
    have hK_eq : ((AK * BK) * S ^ 2) * ((hessEval f u v : K) * (AK * BK)) =
        ((AK * BK) * S ^ 2) * (9 * ((a₀ * b₀ : ℕ) : K) ^ 2 *
          (((u : K) * u₁ + (v : K) * u₂) * ((u : K) * v₁ + (v : K) * v₂))) := by
      have hhe : (hessEval f u v : K) =
          ((f.2.1 : K) ^ 2 - 3 * (f.1 : K) * (f.2.2.1 : K)) * (u : K) ^ 2 +
          ((f.2.1 : K) * (f.2.2.1 : K) - 9 * (f.1 : K) * (f.2.2.2 : K)) * (u : K) * (v : K) +
          ((f.2.2.1 : K) ^ 2 - 3 * (f.2.1 : K) * (f.2.2.2 : K)) * (v : K) ^ 2 := by
        dsimp only [hessEval, hessP, hessQ, hessR]; push_cast; rfl
      rw [hhe]
      linear_combination (u : K) ^ 2 * hP + (u : K) * (v : K) * hQ + (v : K) ^ 2 * hR
    have hfac_ne : (AK * BK) * S ^ 2 ≠ 0 := mul_ne_zero hAB_ne (pow_ne_zero 2 hS_ne)
    have hK2 := mul_left_cancel₀ hfac_ne hK_eq
    have hz_eq : (u • e₁ + v • e₂).1 = (u : K) * u₁ + (v : K) * u₂ := by
      rw [ok_zsmul_add_coe d u v e₁ e₂, Algebra.smul_def, Algebra.smul_def]
      change ((u : ℚ) : K) * u₁ + ((v : ℚ) : K) * u₂ = (u : K) * u₁ + (v : K) * u₂
      rw [Rat.cast_intCast, Rat.cast_intCast]
    have hz_conj : conjK d (u • e₁ + v • e₂).1 = (u : K) * v₁ + (v : K) * v₂ := by
      rw [hz_eq, map_add, map_mul, map_mul, map_intCast (conjK d) u, map_intCast (conjK d) v]
    have hprod_z : ((u : K) * u₁ + (v : K) * u₂) * ((u : K) * v₁ + (v : K) * v₂) =
        (normK d (u • e₁ + v • e₂).1 : K) := by
      rw [← hz_eq, ← hz_conj, mul_conjK]
    rw [hprod_z, hAB_eq] at hK2
    have hK3 : (((hessEval f u v : ℚ) * normK d α.1 : ℚ) : K) =
        ((9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 * normK d (u • e₁ + v • e₂).1 : ℚ) : K) := by
      rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow, Rat.cast_natCast]
      exact hK2
    exact Rat.cast_injective hK3

private lemma build_cubic_of_class (hd_sq : Squarefree d)
    (x : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1}) :
    ∃ (I : (Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))⁰)
      (a₀ b₀ : ℕ)
      (e₂ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))
      (α : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))
      (f : ℤ × ℤ × ℤ × ℤ),
      ClassGroup.mk0 I = x.1 ∧
      0 < a₀ ∧ 0 < b₀ ∧
      ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∈ I.1 ∧
      e₂ ∈ I.1 ∧
      coord2 d hd_sq e₂ = (b₀ : ℤ) ∧
      (∀ z ∈ I.1, ∃ u v : ℤ, z = u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂) ∧
      I.1 * I.1.map (conjOK d).toRingHom =
        Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))} ∧
      normK d α.1 ≠ 0 ∧
      cubicIrred f ∧
      cubicDisc f = -27 * fundDisc d ∧
      (∀ u v : ℤ, (hessEval f u v : ℚ) * normK d α.1 =
        9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 *
          normK d ((u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂).1)) := by
  have := instNumberFieldK d
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  obtain ⟨I, hI_mk⟩ := ClassGroup.mk0_surjective x.1
  have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  have hI3_one : ClassGroup.mk0 (I ^ 3) = 1 := by
    rw [map_pow, hI_mk, x.2.1]
  have hI3_princ0 : ((I ^ 3 : (Ideal OK)⁰) : Ideal OK).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I ^ 3).2).mp hI3_one
  have hI3_princ : (I.1 ^ 3).IsPrincipal := by
    have hcoe : ((I ^ 3 : (Ideal OK)⁰) : Ideal OK) = I.1 ^ 3 := by
      simp [pow_succ, pow_zero]
    rwa [hcoe] at hI3_princ0
  obtain ⟨α, hI3_span⟩ := hI3_princ.principal
  change I.1 ^ 3 = Ideal.span {α} at hI3_span
  have hα_ne : α ≠ 0 := by
    intro h0
    have hbot : I.1 ^ 3 = ⊥ := by rw [hI3_span, h0, Ideal.span_singleton_zero]
    exact pow_ne_zero 3 hI_ne hbot
  have hα_norm_ne : normK d α.1 ≠ 0 := by
    intro h0
    exact hα_ne (Subtype.ext ((normK_eq_zero_iff d α.1).mp h0))
  obtain ⟨a₀, b₀, e₂, ha₀, hb₀, ha₀_mem, he₂_mem, he₂_c2, hspan, _, hprod⟩ :=
    exists_hermite_basis d hd_sq I.1 hI_ne
  let e₁ : OK := ((a₀ : ℤ) : OK)
  have hmem3 : ∀ z₁ ∈ I.1, ∀ z₂ ∈ I.1, ∀ z₃ ∈ I.1, z₁ * z₂ * z₃ ∈ Ideal.span {α} := by
    intro z₁ h₁ z₂ h₂ z₃ h₃
    rw [← hI3_span, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, pow_two I.1]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h₁ h₂) h₃
  obtain ⟨w₀, hw₀⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₁ ha₀_mem e₁ ha₀_mem; rwa [show e₁ * e₁ * e₁ = e₁ ^ 3 by ring] at this)
  obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₁ ha₀_mem e₂ he₂_mem; rwa [show e₁ * e₁ * e₂ = e₁ ^ 2 * e₂ by ring] at this)
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₂ he₂_mem e₂ he₂_mem; rwa [show e₁ * e₂ * e₂ = e₁ * e₂ ^ 2 by ring] at this)
  obtain ⟨w₃, hw₃⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₂ he₂_mem e₂ he₂_mem e₂ he₂_mem; rwa [show e₂ * e₂ * e₂ = e₂ ^ 3 by ring] at this)
  have hnorm_sq : (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6 :=
    normK_sq_of_cube_principal d ha₀ hb₀ hprod hI3_span
  have hirr_f := cubic_irred_of_ideal d hd_sq I (hI_mk ▸ x.2.2) ha₀ hb₀ ha₀_mem he₂_mem he₂_c2
    hI3_span hw₀ hw₁ hw₂ hw₃
  obtain ⟨hdisc_f, hhess_f⟩ := cubic_disc_hess_of_ideal d hd_sq he₂_c2 hα_norm_ne hnorm_sq hw₀ hw₁ hw₂ hw₃
  exact ⟨I, a₀, b₀, e₂, α,
    (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃),
    hI_mk, ha₀, hb₀, ha₀_mem, he₂_mem, he₂_c2, hspan, hprod, hα_norm_ne, hirr_f, hdisc_f, hhess_f⟩

private lemma main_H1_for_d (hd_sq : Squarefree d) :
    ∃ φ : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1} →
        Set (ℤ × ℤ × ℤ × ℤ),
      (∀ x, ∃ f : ℤ × ℤ × ℤ × ℤ,
        φ x = cubicOrbit f ∧ cubicIrred f ∧ cubicDisc f = -27 * fundDisc d) ∧
      (∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹) := by
  have := instNumberFieldK d
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let OK := NumberField.RingOfIntegers K
  choose I a₀ b₀ e₂ α f hI_mk ha₀ hb₀ ha₀_mem he₂_mem he₂_c2 hspan hprod hα_ne hirr_f hdisc_f hhess_f using
    build_cubic_of_class d hd_sq
  refine ⟨fun x => cubicOrbit (f x), fun x => ⟨f x, rfl, hirr_f x, hdisc_f x⟩, ?_⟩
  intro x y hxy
  dsimp only at hxy
  have hmem : f y ∈ cubicOrbit (f x) := by rw [hxy]; exact mem_cubicOrbit_self (f y)
  rcases hmem with ⟨p, q, r, s, hdet, hact⟩
  have hdet_sq : (p * s - q * r) ^ 2 = 1 := by rcases hdet with h1 | h1 <;> rw [h1] <;> ring
  let e₁x : OK := ((a₀ x : ℤ) : OK)
  let e₁y : OK := ((a₀ y : ℤ) : OK)
  let w₁ : OK := p • e₁x + r • e₂ x
  let w₂ : OK := q • e₁x + s • e₂ x
  have hw1_mem : w₁ ∈ (I x).1 :=
    (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (ha₀_mem x))
      (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (he₂_mem x))
  have hw2_mem : w₂ ∈ (I x).1 :=
    (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (ha₀_mem x))
      (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (he₂_mem x))
  have hw_span : ∀ z ∈ (I x).1, ∃ u v : ℤ, z = u • w₁ + v • w₂ := by
    intro z hz
    obtain ⟨u', v', rfl⟩ := hspan x z hz
    let ε : ℤ := p * s - q * r
    have hε2 : ε * ε = 1 := by dsimp only [ε]; linarith
    refine ⟨ε * (s * u' - q * v'), ε * (-r * u' + p * v'), ?_⟩
    dsimp only [w₁, w₂, e₁x]
    simp only [zsmul_eq_mul]
    have hεc : (ε : OK) * (ε : OK) = 1 := by rw [← Int.cast_mul, hε2]; rfl
    have hdetc : (p : OK) * (s : OK) - (q : OK) * (r : OK) = (ε : OK) := by
      dsimp only [ε]; push_cast; rfl
    push_cast
    linear_combination -((u' : OK) * (a₀ x : OK) + (v' : OK) * e₂ x) * hεc -
      ((u' : OK) * (a₀ x : OK) + (v' : OK) * e₂ x) * ((ε : OK) * hdetc)
  let det_w : ℚ := reK d w₁.1 * imK d w₂.1 - imK d w₁.1 * reK d w₂.1
  have hdet_w_ne : det_w ≠ 0 := by
    have hw_det : det_w = (p * s - q * r : ℚ) * (reK d e₁x.1 * imK d (e₂ x).1 - imK d e₁x.1 * reK d (e₂ x).1) := by
      dsimp only [det_w, w₁, w₂]
      rw [ok_zsmul_add_coe d p r e₁x (e₂ x), ok_zsmul_add_coe d q s e₁x (e₂ x)]
      simp only [map_add, map_smul, smul_eq_mul]; ring
    have he1_coe : e₁x.1 = ((a₀ x : ℚ) : K) := by
      dsimp only [e₁x]; rw [ok_coe_intCast]; push_cast; rfl
    have he1_re : reK d e₁x.1 = (a₀ x : ℚ) := by rw [he1_coe, reK_ratCast]
    have he1_im : imK d e₁x.1 = 0 := by rw [he1_coe, imK_ratCast]
    have he2_im : imK d (e₂ x).1 = (b₀ x : ℚ) * imK d (ωK d) := by
      have hsub := sub_conjK_eq_coord2 d hd_sq (e₂ x)
      rw [he₂_c2 x, sub_conjK] at hsub
      have h1 := congrArg (imK d) hsub
      have hm1 : ((2 * imK d (e₂ x).1 : ℚ) : K) * θ d = (2 * imK d (e₂ x).1) • θ d := by
        rw [Algebra.smul_def]; rfl
      have hm2 : ((b₀ x : ℤ) : K) * ((δ₀ d : K) * θ d) = ((b₀ x : ℚ) * δ₀ d) • θ d := by
        rw [Algebra.smul_def]
        change ((b₀ x : ℤ) : K) * ((δ₀ d : K) * θ d) = (((b₀ x : ℚ) * δ₀ d : ℚ) : K) * θ d
        push_cast; ring
      rw [hm1, hm2, map_smul, map_smul, imK_θ, smul_eq_mul, smul_eq_mul] at h1
      dsimp only [δ₀] at h1; rw [imK_ωK]; split_ifs at h1 ⊢ <;> linarith
    rw [hw_det, he1_re, he1_im, he2_im]
    have hps_ne : (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) ≠ 0 := by
      have h1' : (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) = 1 ∨
          (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) = -1 := by
        rcases hdet with h1 | h1
        · left; exact_mod_cast h1
        · right; exact_mod_cast h1
      rcases h1' with h1 | h1 <;> rw [h1] <;> norm_num
    have ha_ne : (a₀ x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ha₀ x).ne'
    have hb_ne : (b₀ x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb₀ x).ne'
    have him_ne : imK d (ωK d) ≠ 0 := by rw [imK_ωK]; split_ifs <;> norm_num
    have : (p * s - q * r : ℚ) * ((a₀ x : ℚ) * ((b₀ x : ℚ) * imK d (ωK d)) - 0 * reK d (e₂ x).1) =
        (p * s - q * r : ℚ) * (a₀ x : ℚ) * (b₀ x : ℚ) * imK d (ωK d) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hps_ne ha_ne) hb_ne) him_ne
  let c₁ : K →ₗ[ℚ] ℚ := (det_w⁻¹ * imK d w₂.1) • reK d - (det_w⁻¹ * reK d w₂.1) • imK d
  let c₂ : K →ₗ[ℚ] ℚ := (-(det_w⁻¹ * imK d w₁.1)) • reK d + (det_w⁻¹ * reK d w₁.1) • imK d
  have hc_w1 : c₁ w₁.1 = 1 ∧ c₂ w₁.1 = 0 := by
    constructor
    · dsimp only [c₁]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
    · dsimp only [c₂]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hc_w2 : c₁ w₂.1 = 0 ∧ c₂ w₂.1 = 1 := by
    constructor
    · dsimp only [c₁]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    · dsimp only [c₂]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
  have hdecomp : ∀ z : K, z = (c₁ z) • w₁.1 + (c₂ z) • w₂.1 := by
    intro z
    apply eq_of_reK_imK d
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c₁, c₂]; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c₁, c₂]; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
  let L : K →ₗ[ℚ] K := c₁.smulRight e₁y.1 + c₂.smulRight (e₂ y).1
  have hL_comb : ∀ u v : ℤ, L ((u • w₁ + v • w₂).1) = (u • e₁y + v • e₂ y).1 := by
    intro u v
    rw [ok_zsmul_add_coe d u v w₁ w₂, ok_zsmul_add_coe d u v e₁y (e₂ y)]
    dsimp only [L]
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, hc_w1.1, hc_w1.2,
      hc_w2.1, hc_w2.2, one_smul, zero_smul, add_zero, zero_add]
  let lam : ℚ := ((a₀ x * b₀ x : ℕ) : ℚ) ^ 2 * normK d (α y).1 /
    (((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1)
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]
    have h1 : ((a₀ x * b₀ x : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ x) (hb₀ x)).ne'
    have h2 : ((a₀ y * b₀ y : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ y) (hb₀ y)).ne'
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (hα_ne y)) (mul_ne_zero (pow_ne_zero 2 h2) (hα_ne x))
  have hnorm_int : ∀ u v : ℤ, normK d (L ((u • w₁ + v • w₂).1)) = lam * normK d ((u • w₁ + v • w₂).1) := by
    intro u v
    rw [hL_comb u v]
    have hhy := hhess_f y u v
    have hact_ev : hessEval (f y) u v = hessEval (f x) (p * u + q * v) (r * u + s * v) := by
      rw [← hact, hessEval_act, hdet_sq, one_mul]
    have hhx := hhess_f x (p * u + q * v) (r * u + s * v)
    have hcomb_eq : (p * u + q * v) • e₁x + (r * u + s * v) • e₂ x = u • w₁ + v • w₂ := by
      dsimp only [w₁, w₂]; simp only [zsmul_eq_mul]; push_cast; ring
    rw [hcomb_eq] at hhx
    rw [hact_ev] at hhy
    have h2 : ((a₀ y * b₀ y : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ y) (hb₀ y)).ne'
    have hden : ((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h2) (hα_ne x)
    have hmul9 : 9 * (((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1 * normK d (u • e₁y + v • e₂ y).1) =
        9 * (((a₀ x * b₀ x : ℕ) : ℚ) ^ 2 * normK d (α y).1 * normK d (u • w₁ + v • w₂).1) := by
      dsimp only [e₁y]
      linear_combination -(normK d (α x).1) * hhy + (normK d (α y).1) * hhx
    dsimp only [lam]
    field_simp [h2, hα_ne x]
    linarith
  have hnorm_all : ∀ z : K, normK d (L z) = lam * normK d z := by
    have h10 := hnorm_int 1 0
    have h01 := hnorm_int 0 1
    have h11 := hnorm_int 1 1
    simp only [one_zsmul, zero_zsmul, add_zero, zero_add] at h10 h01 h11
    have hcross : reK d (L w₁.1) * reK d (L w₂.1) - (d : ℚ) * imK d (L w₁.1) * imK d (L w₂.1) =
        lam * (reK d w₁.1 * reK d w₂.1 - (d : ℚ) * imK d w₁.1 * imK d w₂.1) := by
      have hexp : ∀ a b : K,
          normK d (a + b) = normK d a + normK d b + 2 * (reK d a * reK d b - (d : ℚ) * imK d a * imK d b) := by
        intro a b; simp only [normK, map_add]; ring
      have h11' : normK d (L w₁.1 + L w₂.1) = lam * normK d (w₁.1 + w₂.1) := by
        change normK d (L (w₁.1 + w₂.1)) = lam * normK d (w₁.1 + w₂.1) at h11
        rwa [map_add] at h11
      rw [hexp (L w₁.1) (L w₂.1), hexp w₁.1 w₂.1, h10, h01] at h11'
      linarith
    intro z
    have hdec := hdecomp z
    have hLz : L z = (c₁ z) • L w₁.1 + (c₂ z) • L w₂.1 := by
      conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    have hquad : ∀ (a b : K) (s t : ℚ),
        normK d (s • a + t • b) = s ^ 2 * normK d a + t ^ 2 * normK d b +
          2 * s * t * (reK d a * reK d b - (d : ℚ) * imK d a * imK d b) := by
      intro a b s t; simp only [normK, map_add, map_smul, smul_eq_mul]; ring
    conv_lhs => rw [hLz, hquad]
    conv_rhs => rw [hdec, hquad]
    rw [h10, h01, hcross]; ring
  obtain ⟨γ, hγ_ne, hL_case⟩ := rat_linear_norm_isometry d L lam hlam_ne hnorm_all
  obtain ⟨m, hm_ne, hmγ_int⟩ := exists_int_mul_mem_ok d γ
  let uOK : OK := ⟨(m : K) * γ, hmγ_int⟩
  let vOK : OK := (m : OK)
  have huOK_ne : uOK ≠ 0 := by
    intro h0
    have h1 : (m : K) * γ = 0 := congrArg Subtype.val h0
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm_ne) hγ_ne) h1
  have hvOK_ne : vOK ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hL_mem : ∀ z : OK, z ∈ (I x).1 → ∃ w ∈ (I y).1, L z.1 = w.1 := by
    intro z hz
    obtain ⟨u, v, rfl⟩ := hw_span z hz
    refine ⟨u • e₁y + v • e₂ y,
      (I y).1.add_mem (by rw [zsmul_eq_mul]; exact (I y).1.mul_mem_left _ (ha₀_mem y))
        (by rw [zsmul_eq_mul]; exact (I y).1.mul_mem_left _ (he₂_mem y)),
      hL_comb u v⟩
  have hL_surj : ∀ w : OK, w ∈ (I y).1 → ∃ z ∈ (I x).1, L z.1 = w.1 := by
    intro w hw
    obtain ⟨u, v, rfl⟩ := hspan y w hw
    refine ⟨u • w₁ + v • w₂,
      (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ hw1_mem)
        (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ hw2_mem),
      hL_comb u v⟩
  rcases hL_case with hL_id | hL_conj
  · left
    rw [← hI_mk x, ← hI_mk y, ClassGroup.mk0_eq_mk0_iff]
    refine ⟨vOK, uOK, hvOK_ne, huOK_ne, ?_⟩
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨z, hz, hLz⟩ := hL_surj b hb
      have heq : vOK * b = uOK * z := by
        apply Subtype.ext
        change (m : K) * b.1 = ((m : K) * γ) * z.1
        rw [← hLz, hL_id]; ring
      have h1 : vOK * r * b = uOK * (r * z) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I x).1.mul_mem_left r hz)
    · rw [Ideal.mul_le]
      intro a ha z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨w, hw, hLz⟩ := hL_mem z hz
      have heq : uOK * z = vOK * w := by
        apply Subtype.ext
        change ((m : K) * γ) * z.1 = (m : K) * w.1
        rw [← hLz, hL_id]; ring
      have h1 : uOK * r * z = vOK * (r * w) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I y).1.mul_mem_left r hw)
  · right
    let Ic_ideal : Ideal OK := (I x).1.map (conjOK d).toRingHom
    have hIc_ne : Ic_ideal ≠ ⊥ := by
      intro hbot
      have h1 := congrArg Ideal.absNorm hbot
      rw [absNorm_map_conjOK, Ideal.absNorm_bot] at h1
      exact (nonZeroDivisors.ne_zero (I x).2) (Ideal.absNorm_eq_zero_iff.mp h1)
    let Ic : (Ideal OK)⁰ := ⟨Ic_ideal, mem_nonZeroDivisors_of_ne_zero hIc_ne⟩
    have hIc_inv : ClassGroup.mk0 Ic = (ClassGroup.mk0 (I x))⁻¹ := by
      rw [ClassGroup.mk0_eq_mk0_inv_iff]
      refine ⟨((a₀ x * b₀ x : ℕ) : OK),
        Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ x) (hb₀ x)).ne', ?_⟩
      rw [mul_comm]; exact hprod x
    rw [← hI_mk x, ← hI_mk y, ← hIc_inv, ClassGroup.mk0_eq_mk0_iff]
    refine ⟨vOK, uOK, hvOK_ne, huOK_ne, ?_⟩
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨z, hz, hLz⟩ := hL_surj b hb
      have hcz : conjOK d z ∈ Ic_ideal := Ideal.mem_map_of_mem _ hz
      have heq : vOK * b = uOK * conjOK d z := by
        apply Subtype.ext
        change (m : K) * b.1 = ((m : K) * γ) * conjK d z.1
        rw [← hLz, hL_conj]; ring
      have h1 : vOK * r * b = uOK * (r * conjOK d z) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) (Ic_ideal.mul_mem_left r hcz)
    · rw [Ideal.mul_le]
      intro a ha z' hz'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hz : conjOK d z' ∈ (I x).1 := (mem_map_conjOK_iff d (I x).1 z').mp hz'
      obtain ⟨w, hw, hLz⟩ := hL_mem (conjOK d z') hz
      have heq : uOK * z' = vOK * w := by
        apply Subtype.ext
        change ((m : K) * γ) * z'.1 = (m : K) * w.1
        rw [← hLz, hL_conj]
        change ((m : K) * γ) * z'.1 = (m : K) * (γ * conjK d (conjK d z'.1))
        rw [conjK_conjK]; ring
      have h1 : uOK * r * z' = vOK * (r * w) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I y).1.mul_mem_left r hw)

end QuadField

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H1 := by
  intro d hd_sq hirr
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1.main_H1_for_d d hd_sq
