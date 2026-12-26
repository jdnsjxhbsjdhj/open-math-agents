import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2

open Finset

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

private lemma natAbs_cast_real (b : ℤ) : (b.natAbs : ℝ) = |(b : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

private lemma toNat_cast_real {a : ℤ} (ha : 0 ≤ a) : (a.toNat : ℝ) = (a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg ha

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma cubicAct_comp (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicAct p₂ q₂ r₂ s₂ (cubicAct p₁ q₁ r₁ s₁ f) =
      cubicAct (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
               (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicDisc_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicDisc (cubicAct p q r s f) = (p * s - q * r) ^ 6 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicDisc, cubicAct]; ring

private lemma cubicEval_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    cubicEval (cubicAct p q r s f) x y = cubicEval f (p * x + q * y) (r * x + s * y) := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicEval, cubicAct]; ring

private lemma cubicEquiv_equivalence : Equivalence cubicEquiv where
  refl f := ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩
  symm := by
    rintro f₁ f₂ ⟨p, q, r, s, hdet, rfl⟩
    rcases hdet with h1 | h1
    · refine ⟨s, -q, -r, p, Or.inl (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * s + q * -r = 1 := by linarith
      have e2 : p * -q + q * p = 0 := by ring
      have e3 : r * s + s * -r = 0 := by ring
      have e4 : r * -q + s * p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
    · refine ⟨-s, q, r, -p, Or.inr (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * -s + q * r = 1 := by linarith
      have e2 : p * q + q * -p = 0 := by ring
      have e3 : r * -s + s * r = 0 := by ring
      have e4 : r * q + s * -p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
  trans := by
    rintro f₁ f₂ f₃ ⟨p₁, q₁, r₁, s₁, hd₁, rfl⟩ ⟨p₂, q₂, r₂, s₂, hd₂, rfl⟩
    refine ⟨p₁ * p₂ + q₁ * r₂, p₁ * q₂ + q₁ * s₂, r₁ * p₂ + s₁ * r₂, r₁ * q₂ + s₁ * s₂, ?_,
      (cubicAct_comp p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ f₁).symm⟩
    have hmul : (p₁ * p₂ + q₁ * r₂) * (r₁ * q₂ + s₁ * s₂) -
        (p₁ * q₂ + q₁ * s₂) * (r₁ * p₂ + s₁ * r₂) =
        (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) := by ring
    rw [hmul]
    rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2 <;> simp [h1, h2]

private lemma cubicOrbit_eq_of_equiv {f₁ f₂ : ℤ × ℤ × ℤ × ℤ} (h : cubicEquiv f₁ f₂) :
    cubicOrbit f₁ = cubicOrbit f₂ := by
  ext g
  exact ⟨fun h1 => cubicEquiv_equivalence.trans (cubicEquiv_equivalence.symm h) h1,
    fun h2 => cubicEquiv_equivalence.trans h h2⟩

private lemma hess_disc_identity (f : ℤ × ℤ × ℤ × ℤ) :
    4 * hessP f * hessR f - hessQ f ^ 2 = 3 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicDisc]; ring

private lemma syzygy_identity (f : ℤ × ℤ × ℤ × ℤ) :
    27 * f.1 ^ 2 * cubicDisc f + (2 * f.2.1 * hessP f - 3 * f.1 * hessQ f) ^ 2 =
      4 * hessP f ^ 3 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, cubicDisc]; ring

private lemma syzygy_raw (a b c d : ℤ) :
    27 * a ^ 2 * cubicDisc (a, b, c, d) + (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) ^ 2 =
      4 * (b ^ 2 - 3 * a * c) ^ 3 := by
  simp only [cubicDisc]; ring

private lemma hessP_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessP (cubicAct p q r s f) =
      hessP f * p ^ 2 + hessQ f * p * r + hessR f * r ^ 2 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination ((b ^ 2 - 3 * a * c) * p ^ 2 + (b * c - 9 * a * d) * p * r +
    (c ^ 2 - 3 * b * d) * r ^ 2) * h1

private lemma hessQ_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessQ (cubicAct p q r s f) =
      2 * hessP f * p * q + hessQ f * (p * s + q * r) + 2 * hessR f * r * s := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination (2 * (b ^ 2 - 3 * a * c) * p * q + (b * c - 9 * a * d) * (p * s + q * r) +
    2 * (c ^ 2 - 3 * b * d) * r * s) * h1

private lemma hessR_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessR (cubicAct p q r s f) =
      hessP f * q ^ 2 + hessQ f * q * s + hessR f * s ^ 2 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination ((b ^ 2 - 3 * a * c) * q ^ 2 + (b * c - 9 * a * d) * q * s +
    (c ^ 2 - 3 * b * d) * s ^ 2) * h1

private lemma gauss_reduce_real_qf (A B C : ℝ) (hA : 0 < A) (hΔ : 0 < 4 * A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      let A' := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
      let B' := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
        2 * C * (r : ℝ) * (s : ℝ)
      let C' := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
      0 < A' ∧ |B'| ≤ A' ∧ A' ≤ C' := by
  set Q : ℤ × ℤ → ℝ := fun v => A * (v.1 : ℝ) ^ 2 + B * (v.1 : ℝ) * (v.2 : ℝ) + C * (v.2 : ℝ) ^ 2
  have hQ_pos : ∀ v : ℤ × ℤ, v ≠ (0, 0) → 0 < Q v := by
    rintro ⟨x, y⟩ hxy
    have h4 : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
      dsimp only [Q]; ring
    have hpos : 0 < 4 * A * Q (x, y) := by
      rw [h4]
      by_cases hy : y = 0
      · have hx : x ≠ 0 := fun h => hxy (Prod.ext h hy)
        have hxr : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
        have hsq : 0 < (2 * A * (x : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hxr)
        simp only [hy, Int.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero]
        exact hsq
      · have hyr : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
        have h2 : 0 < (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := mul_pos hΔ (sq_pos_of_ne_zero hyr)
        nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
    nlinarith
  set Rmax : ℕ := Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) + 1
  set Pmax : ℕ := Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) + 1
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(Pmax : ℤ)) (Pmax : ℤ) ×ˢ Finset.Icc (-(Rmax : ℤ)) (Rmax : ℤ)).filter (fun v => v ≠ (0, 0))
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, and_true, not_false_eq_true]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨⟨p, r⟩, hpr_mem, hpr_min⟩ := box.exists_min_image Q ⟨(1, 0), h10⟩
  have hpr_ne : (p, r) ≠ (0, 0) := (Finset.mem_filter.mp hpr_mem).2
  have hQ_le_A : Q (p, r) ≤ A := by
    have h1 := hpr_min (1, 0) h10
    have hQ10 : Q (1, 0) = A := by dsimp only [Q]; ring
    linarith
  have hglob : ∀ v : ℤ × ℤ, v ≠ (0, 0) → Q (p, r) ≤ Q v := by
    rintro ⟨x, y⟩ hxy
    by_cases hQxy : Q (x, y) ≤ A
    · have h4 : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
        have hid : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
          dsimp only [Q]; ring
        nlinarith
      have hy_bound : |(y : ℝ)| ≤ (Rmax : ℝ) := by
        have hsq : (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have hsq2 : (Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)|) ^ 2 ≤ (2 * A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hΔ.le, sq_abs]; exact hsq
        have hsqrt_pos : 0 < Real.sqrt (4 * A * C - B ^ 2) := Real.sqrt_pos.mpr hΔ
        have hle : Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)| ≤ 2 * A := by
          nlinarith [mul_nonneg hsqrt_pos.le (abs_nonneg (y : ℝ))]
        have hdiv : |(y : ℝ)| ≤ 2 * A / Real.sqrt (4 * A * C - B ^ 2) := (le_div_iff₀' hsqrt_pos).mpr hle
        have hceil := Nat.le_ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2))
        have hr : (Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) : ℝ) ≤ (Rmax : ℝ) := by
          dsimp only [Rmax]; push_cast; linarith
        linarith
      have hx_bound : |(x : ℝ)| ≤ (Pmax : ℝ) := by
        have hsq : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [mul_nonneg hΔ.le (sq_nonneg (y : ℝ))]
        have habs : |2 * A * (x : ℝ) + B * (y : ℝ)| ≤ 2 * A := by
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have htri : (2 * A) * |(x : ℝ)| ≤ 2 * A + |B| * |(y : ℝ)| := by
          have h1 : |2 * A * (x : ℝ)| ≤ |2 * A * (x : ℝ) + B * (y : ℝ)| + |-(B * (y : ℝ))| := by
            have := abs_add_le (2 * A * (x : ℝ) + B * (y : ℝ)) (-(B * (y : ℝ)))
            simpa [add_neg_cancel_right] using this
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hA] at h1
          linarith
        have hBy : |B| * |(y : ℝ)| ≤ |B| * (Rmax : ℝ) := mul_le_mul_of_nonneg_left hy_bound (abs_nonneg B)
        have h2Ax : (2 * A) * |(x : ℝ)| ≤ (2 * A) * (1 + |B| * (Rmax : ℝ) / (2 * A)) := by
          have h2A_ne : (2 * A : ℝ) ≠ 0 := by linarith
          field_simp [h2A_ne]; linarith
        have hx1 : |(x : ℝ)| ≤ 1 + |B| * (Rmax : ℝ) / (2 * A) := by nlinarith
        have hceil := Nat.le_ceil (1 + |B| * (Rmax : ℝ) / (2 * A))
        have hp : (Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) : ℝ) ≤ (Pmax : ℝ) := by
          dsimp only [Pmax]; push_cast; linarith
        linarith
      have hx_int : -(Pmax : ℤ) ≤ x ∧ x ≤ (Pmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      have hy_int : -(Rmax : ℤ) ≤ y ∧ y ≤ (Rmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hy_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      exact hpr_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx_int, Finset.mem_Icc.mpr hy_int⟩, hxy⟩)
    · linarith
  have hgcd : Int.gcd p r = 1 := by
    set g : ℕ := Int.gcd p r
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hpos
      · exfalso; exact hpr_ne (Prod.ext (Int.gcd_eq_zero_iff.mp hg0).1 (Int.gcd_eq_zero_iff.mp hg0).2)
      · exact hpos
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p r
    obtain ⟨r', hr'⟩ := Int.gcd_dvd_right p r
    have hpr'_ne : (p', r') ≠ (0, 0) := by
      intro h0
      have hp'0 : p' = 0 := congrArg Prod.fst h0; have hr'0 : r' = 0 := congrArg Prod.snd h0
      rw [hp'0, mul_zero] at hp'; rw [hr'0, mul_zero] at hr'
      exact hpr_ne (Prod.ext hp' hr')
    have hQscale : Q (p, r) = (g : ℝ) ^ 2 * Q (p', r') := by
      dsimp only [Q]
      have hpR : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
      have hrR : (r : ℝ) = (g : ℝ) * (r' : ℝ) := by exact_mod_cast hr'
      rw [hpR, hrR]; ring
    have hQ'_pos : 0 < Q (p', r') := hQ_pos (p', r') hpr'_ne
    have hQ_le : Q (p, r) ≤ Q (p', r') := hglob (p', r') hpr'_ne
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbez := Int.gcd_eq_gcd_ab p r
  rw [hgcd] at hbez; push_cast at hbez
  set s₀ : ℤ := Int.gcdA p r; set q₀ : ℤ := -(Int.gcdB p r)
  have hdet₀ : p * s₀ - q₀ * r = 1 := by dsimp only [s₀, q₀]; linarith
  set A₁ : ℝ := Q (p, r)
  set B₁ : ℝ := 2 * A * (p : ℝ) * (q₀ : ℝ) + B * ((p : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s₀ : ℝ)
  have hA₁_pos : 0 < A₁ := hQ_pos (p, r) hpr_ne
  set k : ℤ := round (-B₁ / (2 * A₁))
  set q : ℤ := q₀ + k * p; set s : ℤ := s₀ + k * r
  have hdet : p * s - q * r = 1 := by dsimp only [q, s]; linarith
  refine ⟨p, q, r, s, hdet, ?_⟩; dsimp only
  have hA_eq : A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2 = A₁ := rfl
  have hB_eq : 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
      2 * C * (r : ℝ) * (s : ℝ) = B₁ + 2 * (k : ℝ) * A₁ := by
    have hqR : (q : ℝ) = (q₀ : ℝ) + (k : ℝ) * (p : ℝ) := by dsimp only [q]; push_cast; ring
    have hsR : (s : ℝ) = (s₀ : ℝ) + (k : ℝ) * (r : ℝ) := by dsimp only [s]; push_cast; ring
    rw [hqR, hsR]; dsimp only [A₁, B₁, Q]; ring
  have hqs_ne : (q, s) ≠ (0, 0) := by
    intro h0; have hq0 : q = 0 := congrArg Prod.fst h0; have hs0 : s = 0 := congrArg Prod.snd h0
    rw [hq0, hs0] at hdet; omega
  refine ⟨hA₁_pos, ?_, ?_⟩
  · rw [hA_eq, hB_eq]
    have hround : |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (-B₁ / (2 * A₁))
    have hmul : |2 * A₁| * |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ |2 * A₁| * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround (abs_nonneg _)
    rw [← abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A₁)] at hmul
    have heq : 2 * A₁ * ((k : ℝ) - (-B₁ / (2 * A₁))) = B₁ + 2 * (k : ℝ) * A₁ := by
      have h2A : (2 * A₁ : ℝ) ≠ 0 := by linarith
      field_simp [h2A]; ring
    rw [heq] at hmul; linarith
  · rw [hA_eq]; exact hglob (q, s) hqs_ne

private lemma exists_reduced_pos (Y : ℕ) (f : ℤ × ℤ × ℤ × ℤ)
    (hirr : cubicIrred f) (hpos : 0 < cubicDisc f) (hle : cubicDisc f ≤ (Y : ℤ)) :
    ∃ g : ℤ × ℤ × ℤ × ℤ, cubicEquiv f g ∧ 1 ≤ g.1 ∧
      0 < cubicDisc g ∧ cubicDisc g ≤ (Y : ℤ) ∧ |hessQ g| ≤ hessP g ∧ hessP g ≤ hessR g := by
  have ha_ne : f.1 ≠ 0 := by have h := hirr 1 0 (Or.inl one_ne_zero); simpa [cubicEval] using h
  have hP_pos : 0 < hessP f := by
    have hsyz := syzygy_identity f
    have h27 : 0 < 27 * f.1 ^ 2 * cubicDisc f := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ha_ne)) hpos
    have h4P3 : 0 < 4 * hessP f ^ 3 := by nlinarith [sq_nonneg (2 * f.2.1 * hessP f - 3 * f.1 * hessQ f)]
    by_contra hle0
    have hP0 : hessP f ≤ 0 := not_lt.mp hle0
    have hP3 : hessP f ^ 3 ≤ 0 := by nlinarith [sq_nonneg (hessP f)]
    linarith
  have hΔ : (0 : ℝ) < 4 * (hessP f : ℝ) * (hessR f : ℝ) - (hessQ f : ℝ) ^ 2 := by
    have h1 : (4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) = 3 * cubicDisc f := hess_disc_identity f
    have h2 : (0 : ℤ) < 3 * cubicDisc f := by omega
    have h3 : (0 : ℝ) < ((3 * cubicDisc f : ℤ) : ℝ) := by exact_mod_cast h2
    have h4 : ((4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) : ℝ) =
        4 * (hessP f : ℝ) * (hessR f : ℝ) - (hessQ f : ℝ) ^ 2 := by push_cast; ring
    linarith [show ((4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) : ℝ) = ((3 * cubicDisc f : ℤ) : ℝ) from by exact_mod_cast h1]
  obtain ⟨p, q, r, s, hdet, hA', hB', hC'⟩ :=
    gauss_reduce_real_qf (hessP f : ℝ) (hessQ f : ℝ) (hessR f : ℝ) (by exact_mod_cast hP_pos) hΔ
  let f₁ : ℤ × ℤ × ℤ × ℤ := cubicAct p q r s f
  have heq₁ : cubicEquiv f f₁ := ⟨p, q, r, s, Or.inl hdet, rfl⟩
  have hdisc₁ : cubicDisc f₁ = cubicDisc f := by dsimp only [f₁]; rw [cubicDisc_act, hdet]; ring
  have hP₁ : (hessP f₁ : ℝ) = (hessP f : ℝ) * (p : ℝ) ^ 2 + (hessQ f : ℝ) * (p : ℝ) * (r : ℝ) +
      (hessR f : ℝ) * (r : ℝ) ^ 2 := by dsimp only [f₁]; rw [hessP_act p q r s hdet]; push_cast; ring
  have hQ₁ : (hessQ f₁ : ℝ) = 2 * (hessP f : ℝ) * (p : ℝ) * (q : ℝ) +
      (hessQ f : ℝ) * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) + 2 * (hessR f : ℝ) * (r : ℝ) * (s : ℝ) := by
    dsimp only [f₁]; rw [hessQ_act p q r s hdet]; push_cast; ring
  have hR₁ : (hessR f₁ : ℝ) = (hessP f : ℝ) * (q : ℝ) ^ 2 + (hessQ f : ℝ) * (q : ℝ) * (s : ℝ) +
      (hessR f : ℝ) * (s : ℝ) ^ 2 := by dsimp only [f₁]; rw [hessR_act p q r s hdet]; push_cast; ring
  have hQP₁ : |hessQ f₁| ≤ hessP f₁ := by
    have hR : |(hessQ f₁ : ℝ)| ≤ (hessP f₁ : ℝ) := by rw [hQ₁, hP₁]; exact hB'
    exact_mod_cast hR
  have hPR₁ : hessP f₁ ≤ hessR f₁ := by
    have hR : (hessP f₁ : ℝ) ≤ (hessR f₁ : ℝ) := by rw [hP₁, hR₁]; exact hC'
    exact_mod_cast hR
  have hf₁_ne : f₁.1 ≠ 0 := by
    have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by by_contra h; push Not at h; rw [h.1, h.2] at hdet; omega
    have h := hirr p r hpr_ne
    intro h0
    apply h
    have hev : cubicEval f₁ 1 0 = cubicEval f p r := by dsimp only [f₁]; rw [cubicEval_act]; simp
    rw [← hev]; simp [cubicEval, h0]
  by_cases ha1 : 0 < f₁.1
  · exact ⟨f₁, heq₁, by omega, by rw [hdisc₁]; exact hpos, by rw [hdisc₁]; exact hle, hQP₁, hPR₁⟩
  · let f₂ : ℤ × ℤ × ℤ × ℤ := cubicAct (-1) 0 0 (-1) f₁
    have heq₂ : cubicEquiv f f₂ := cubicEquiv_equivalence.trans heq₁ ⟨-1, 0, 0, -1, Or.inl (by ring), rfl⟩
    have hf₂_eq : f₂ = (-f₁.1, -f₁.2.1, -f₁.2.2.1, -f₁.2.2.2) := by
      rcases f₁ with ⟨a1, b1, c1, d1⟩; dsimp only [f₂, cubicAct]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have hdisc₂ : cubicDisc f₂ = cubicDisc f₁ := by dsimp only [f₂]; rw [cubicDisc_act]; ring
    have hP₂ : hessP f₂ = hessP f₁ := by rw [hf₂_eq]; simp only [hessP]; ring
    have hQ₂ : hessQ f₂ = hessQ f₁ := by rw [hf₂_eq]; simp only [hessQ]; ring
    have hR₂ : hessR f₂ = hessR f₁ := by rw [hf₂_eq]; simp only [hessR]; ring
    refine ⟨f₂, heq₂, ?_, by rw [hdisc₂, hdisc₁]; exact hpos, by rw [hdisc₂, hdisc₁]; exact hle,
      by rw [hQ₂, hP₂]; exact hQP₁, by rw [hP₂, hR₂]; exact hPR₁⟩
    rw [hf₂_eq]; dsimp only; omega

private lemma sum_rpow_neg_le_of_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-α)) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction N with
  | zero => simp [Real.zero_rpow h1α.ne']
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, Nat.cast_one, Real.one_rpow,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      rw [one_div, mul_one]; exact (one_le_inv₀ h1α).mpr (by linarith)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiff : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
          (1 / (1 - α)) * (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) := by
        have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          intro x hx
          exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
          intro x hx
          have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
          simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
          (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one] at hslope
        have hc_pos : 0 < c := lt_trans hm_pos hc.1
        have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
          have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
          rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
        have hmul : (1 - α) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α) := by
          rw [← hslope]; exact mul_le_mul_of_nonneg_left hmono h1α.le
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1α]; linarith
      linarith

private lemma sum_rpow_neg_tail_le (α : ℝ) (hα : 1 < α) (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc M N, (k : ℝ) ^ (-α)) ≤ (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
        (1 / (α - 1)) * ((m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
      simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
      (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
    have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hc_pos : 0 < c := lt_trans hm_pos hc.1
    have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
      have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
      rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
    have hmul : (α - 1) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
      have h1 : (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) = (α - 1) * c ^ (-α) := by linarith
      rw [h1]; exact mul_le_mul_of_nonneg_left hmono hα1.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα1]; linarith
  have hmain : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc M (M + n), (k : ℝ) ^ (-α)) ≤
        (M : ℝ) ^ (-α) + (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      have hIcc : Finset.Icc M (M + (r + 1)) = insert (M + r + 1) (Finset.Icc M (M + r)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + r + 1 ∉ Finset.Icc M (M + r) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hs := hstep (M + r) (by omega)
      have hcast : ((M + (r + 1) : ℕ) : ℝ) = ((M + r + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast]; linarith
  by_cases hMN : M ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hMN
    have h1 := hmain n
    have hnn : 0 ≤ ((M + n : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpow : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hcomb : (M : ℝ) ^ (1 - α) + (1 / (α - 1)) * (M : ℝ) ^ (1 - α) =
        (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hne : α - 1 ≠ 0 := hα1.ne'; field_simp [hne]; ring
    have h2 : (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) ≤
        (1 / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hpos : 0 ≤ (1 / (α - 1) : ℝ) := by positivity
      nlinarith
    linarith
  · rw [Finset.Icc_eq_empty hMN, Finset.sum_empty]; positivity

private lemma card_int_in_interval_le (L U : ℝ) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ (d : ℝ) ∧ (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈L⌉ ⌊U⌋ := fun d hd =>
    Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1, Int.le_floor.mpr (hS d hd).2⟩
  have hR : (S.card : ℝ) ≤ ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  by_cases hle : ⌈L⌉ ≤ ⌊U⌋
  · have hIcc : ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) = ((⌊U⌋ : ℤ) : ℝ) - ((⌈L⌉ : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉ := by omega
      have hcast : (((⌊U⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]; push_cast; ring
    linarith [Int.le_ceil L, Int.floor_le U]
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero] at hR; linarith

private lemma card_int_linear_le (base step L U : ℝ) (hstep : 0 < step) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ base + step * (d : ℝ) ∧ base + step * (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) / step + 1 := by
  have h1 := card_int_in_interval_le ((L - base) / step) ((U - base) / step)
    (div_le_div_of_nonneg_right (by linarith) hstep.le) S fun d hd => by
      obtain ⟨hl, hu⟩ := hS d hd
      exact ⟨(div_le_iff₀ hstep).mpr (by linarith), (le_div_iff₀ hstep).mpr (by linarith)⟩
  have hsub : (U - base) / step - (L - base) / step = (U - L) / step := by ring
  linarith

private lemma sum_a_lt1_le (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (∑ a ∈ Finset.Icc 1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ))), (a : ℝ) ^ (-α)) ≤
      (1 / (1 - α)) * (Y : ℝ) ^ ((1 - α) / 4) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h := sum_rpow_neg_le_of_lt_one α h0 h1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)))
  have hAfl : (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hAfl (by linarith : (0 : ℝ) ≤ 1 - α)
  rw [← Real.rpow_mul hY_pos.le, show (1 / 4 : ℝ) * (1 - α) = (1 - α) / 4 by ring] at hpow
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma sum_c_pos_case1 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b : ℤ)
    (S : Finset ℤ) (hS : ∀ c ∈ S, 1 ≤ b ^ 2 - 3 * (a : ℤ) * c) :
    (∑ c ∈ S, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
      ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      16 + 2 * (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
        3 * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
  classical
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set M : ℝ := ((a : ℝ) * (Y : ℝ)) ^ (2 / 5 : ℝ)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (mul_pos ha_pos hY_pos) _
  let S1 := S.filter fun c => (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M
  let S2 := S.filter fun c => ¬ (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M
  rw [← Finset.sum_filter_add_sum_filter_not S (fun c => (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M)]
  have hS1_card : (S1.card : ℝ) ≤ M / (3 * (a : ℝ)) + 1 := by
    have h1 := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-M) 0 (by linarith) (by linarith) S1
      fun c hc => by
        obtain ⟨hcS, hcM⟩ := Finset.mem_filter.mp hc
        have hP1 : (1 : ℝ) ≤ ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) := by exact_mod_cast hS c hcS
        have hcast : ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) = (b ^ 2 : ℝ) - 3 * (a : ℝ) * (c : ℝ) := by push_cast; ring
        rw [hcast] at hP1 hcM; constructor <;> linarith
    simpa [sub_neg_eq_add, zero_add] using h1
  have hM_div_a : M / (a : ℝ) = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
    dsimp only [M]
    rw [Real.mul_rpow ha_pos.le hY_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ)]
    have h1 : (a : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ) = (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; norm_num
    calc (a : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ)
        = (Y : ℝ) ^ (2 / 5 : ℝ) * ((a : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ)) := by ring
      _ = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [h1]
  have hM2_div_a2 : (M / (3 * (a : ℝ))) * (M / (a : ℝ)) =
      (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have h1 : (M / (3 * (a : ℝ))) * (M / (a : ℝ)) = (1 / 3 : ℝ) * (M / (a : ℝ)) * (M / (a : ℝ)) := by ring
    rw [h1, hM_div_a]
    have hY2 : (Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ) = (Y : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; congr 1; norm_num
    have ha2 : (a : ℝ) ^ (-(3 / 5 : ℝ)) * (a : ℝ) ^ (-(3 / 5 : ℝ)) = (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; norm_num
    calc (1 / 3 : ℝ) * ((Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) *
            ((Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
        = (1 / 3 : ℝ) * ((Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ)) *
            ((a : ℝ) ^ (-(3 / 5 : ℝ)) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
      _ = (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [hY2, ha2]
  have hS1_bound :
      (∑ c ∈ S1, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
        (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
          (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have hpt : ∀ c ∈ S1, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤ M / (a : ℝ) := fun c hc =>
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.mem_filter.mp hc).2 ha_pos.le)
    calc (∑ c ∈ S1, min _ _)
        ≤ ∑ _c ∈ S1, (M / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (S1.card : ℝ) * (M / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M / (3 * (a : ℝ)) + 1) * (M / (a : ℝ)) := mul_le_mul_of_nonneg_right hS1_card (div_nonneg hM_pos.le ha_pos.le)
      _ = (M / (a : ℝ)) + (M / (3 * (a : ℝ))) * (M / (a : ℝ)) := by ring
      _ = _ := by rw [hM2_div_a2, hM_div_a]
  have hS2_bound :
      (∑ c ∈ S2, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
        16 + (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
          (8 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    by_cases hne : S2.Nonempty
    · set c_max : ℤ := S2.max' hne
      have hcmax_mem : c_max ∈ S2 := Finset.max'_mem S2 hne
      have hcmax_gt : M < ((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hcmax_mem).2
      have hY_div_M32 : (Y : ℝ) / M ^ (3 / 2 : ℝ) = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
        dsimp only [M]
        rw [← Real.rpow_mul (mul_nonneg ha_pos.le hY_pos.le),
          show (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 by norm_num,
          Real.mul_rpow ha_pos.le hY_pos.le, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hY_pos.le]
        have hY1 : (Y : ℝ) * (Y : ℝ) ^ (-(3 / 5 : ℝ)) = (Y : ℝ) ^ (2 / 5 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (Y : ℝ)]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc (Y : ℝ) * ((a : ℝ) ^ (-(3 / 5 : ℝ)) * (Y : ℝ) ^ (-(3 / 5 : ℝ)))
            = ((Y : ℝ) * (Y : ℝ) ^ (-(3 / 5 : ℝ))) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by ring
          _ = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [hY1]
      have hS2_ins : S2 = insert c_max (S2.erase c_max) := (Finset.insert_erase hcmax_mem).symm
      rw [hS2_ins, Finset.sum_insert (Finset.notMem_erase c_max S2)]
      have hhead : min (((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) / (a : ℝ))
          ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
          (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
        refine (min_le_right _ _).trans ?_
        rw [← hY_div_M32]
        exact div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hM_pos _)
          (Real.rpow_le_rpow hM_pos.le hcmax_gt.le (by norm_num))
      let m : ℕ := Nat.floor (M / (3 * (a : ℝ)))
      set Kmax : ℕ := (S2.erase c_max).sup (fun c => (c_max - c).toNat)
      have htail :
          (∑ c ∈ S2.erase c_max, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
            ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
          (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) *
            ∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hinj : Set.InjOn (fun c : ℤ => m + (c_max - c).toNat) (S2.erase c_max : Set ℤ) := by
          intro c1 hc1 c2 hc2 heq
          have h1 : c1 < c_max := lt_of_le_of_ne (Finset.le_max' S2 c1 (Finset.mem_of_mem_erase hc1)) (Finset.ne_of_mem_erase hc1)
          have h2 : c2 < c_max := lt_of_le_of_ne (Finset.le_max' S2 c2 (Finset.mem_of_mem_erase hc2)) (Finset.ne_of_mem_erase hc2)
          dsimp only at heq
          omega
        have hsub : (S2.erase c_max).image (fun c : ℤ => m + (c_max - c).toNat) ⊆
            Finset.Icc (m + 1) (m + Kmax) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
          have hlt : c < c_max := lt_of_le_of_ne (Finset.le_max' S2 c (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
          have h2 : (c_max - c).toNat ≤ Kmax := Finset.le_sup (f := fun c => (c_max - c).toNat) hc
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpt : ∀ c ∈ S2.erase c_max,
            min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
              ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
            ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          intro c hc
          refine (min_le_right _ _).trans ?_
          have hlt : c < c_max := lt_of_le_of_ne (Finset.le_max' S2 c (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
          set k : ℕ := (c_max - c).toNat
          have hk_eq : (k : ℤ) = c_max - c := Int.toNat_of_nonneg (by omega)
          have hP_ge : (3 * (a : ℝ)) * ((m + k : ℕ) : ℝ) ≤ ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) := by
            have hm_le : (m : ℝ) ≤ M / (3 * (a : ℝ)) := Nat.floor_le (by positivity)
            have h3am : 3 * (a : ℝ) * (m : ℝ) ≤ M := (le_div_iff₀' (by linarith : (0 : ℝ) < 3 * (a : ℝ))).mp hm_le
            have hdiff : ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) =
                ((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) + 3 * (a : ℝ) * (k : ℝ) := by
              have hkR : (k : ℝ) = (c_max : ℝ) - (c : ℝ) := by exact_mod_cast hk_eq
              rw [hkR]; push_cast; ring
            rw [hdiff, Nat.cast_add]; linarith
          have hpos_lhs : 0 < (3 * (a : ℝ)) * ((m + k : ℕ) : ℝ) := by
            have : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
            positivity
          have hrpow := Real.rpow_le_rpow hpos_lhs.le hP_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hdiv := div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hpos_lhs _) hrpow
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hdiv
          have hrew : (Y : ℝ) / ((3 * (a : ℝ)) ^ (3 / 2 : ℝ) * ((m + k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
              ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), div_mul_eq_div_div, div_eq_mul_inv]
          linarith
        calc (∑ c ∈ S2.erase c_max, min _ _)
            ≤ ∑ c ∈ S2.erase c_max,
                ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ c ∈ S2.erase c_max, ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Finset.mul_sum]
          _ = ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ j ∈ (S2.erase c_max).image (fun c : ℤ => m + (c_max - c).toNat), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [Finset.sum_image hinj]
          _ ≤ ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hsum_j := sum_rpow_neg_tail_le (3 / 2 : ℝ) (by norm_num) (m + 1) (m + Kmax) (by omega)
      have hsum_j' : (∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ))) ≤
          3 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simpa [show (3 / 2 : ℝ) / (3 / 2 - 1) = 3 by norm_num, show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num] using hsum_j
      have htail2 : (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          16 + (8 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
        have hm1_gt : M / (3 * (a : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
          dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (M / (3 * (a : ℝ)))
        have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M / (3 * (a : ℝ))) ^ (-(1 / 2 : ℝ)) := by
          have hpos1 : 0 < M / (3 * (a : ℝ)) := by positivity
          have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) (Real.rpow_le_rpow hpos1.le hm1_gt.le (by norm_num))
        have hbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 3))
          (by positivity : (0 : ℝ) ≤ (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ))
        have hsimp : (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) * (3 * (M / (3 * (a : ℝ))) ^ (-(1 / 2 : ℝ))) =
            (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
          rw [Real.div_rpow hM_pos.le (by positivity), Real.rpow_neg hM_pos.le,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 * (a : ℝ)),
            div_eq_mul_inv ((M ^ (1 / 2 : ℝ))⁻¹), inv_inv]
          have h3a : (3 * (a : ℝ)) ^ (3 / 2 : ℝ) = (3 * (a : ℝ)) * (3 * (a : ℝ)) ^ (1 / 2 : ℝ) := by
            conv_rhs => lhs; rw [← Real.rpow_one (3 * (a : ℝ))]
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
          have hM12 : M ^ (1 / 2 : ℝ) = (a : ℝ) ^ (1 / 5 : ℝ) * (Y : ℝ) ^ (1 / 5 : ℝ) := by
            dsimp only [M]
            rw [← Real.rpow_mul (by positivity), show (2 / 5 : ℝ) * (1 / 2 : ℝ) = 1 / 5 by norm_num,
              Real.mul_rpow ha_pos.le hY_pos.le]
          rw [h3a, hM12]
          have h3a_pos : (3 * (a : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
          have ha15_ne : (a : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          have hY15_ne : (Y : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
          have hY45 : (Y : ℝ) * ((Y : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (Y : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_neg hY_pos.le]; conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hY_pos]; congr 1; norm_num
          have ha65 : ((a : ℝ) * (a : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
            conv_lhs => arg 1; lhs; rw [← Real.rpow_one (a : ℝ)]
            rw [← Real.rpow_add ha_pos, ← Real.rpow_neg ha_pos.le]; congr 1; norm_num
          rw [← hY45, ← ha65]
          field_simp [h3a_pos, ha_ne, ha15_ne, hY15_ne]
        have hpos_term : 0 ≤ (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by positivity
        linarith
      have htail3 := mul_le_mul_of_nonneg_left hsum_j' (by positivity : (0 : ℝ) ≤ (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  linarith

private lemma card_d_pos_le (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (hP : 1 ≤ b ^ 2 - 3 * (a : ℤ) * c) (S : Finset ℤ)
    (hS : ∀ d ∈ S, 0 < cubicDisc (a, b, c, d) ∧ cubicDisc (a, b, c, d) ≤ (Y : ℤ) ∧
      |hessQ (a, b, c, d)| ≤ hessP (a, b, c, d)) :
    (S.card : ℝ) ≤ 2 + min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
      ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  set P : ℝ := ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)
  have hP_pos : 0 < P := by dsimp only [P]; exact_mod_cast (by omega : (0 : ℤ) < b ^ 2 - 3 * (a : ℤ) * c)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hbound1 : (S.card : ℝ) ≤ 2 + P / (a : ℝ) := by
    have h1 := card_int_linear_le (-(b * c : ℝ)) (9 * (a : ℝ)) (-P) P (by linarith) (by linarith) S
      fun d hd => by
        have hQ := (hS d hd).2.2
        have hQR : |(b : ℝ) * (c : ℝ) - 9 * (a : ℝ) * (d : ℝ)| ≤ P := by
          have : (|hessQ (a, b, c, d)| : ℝ) ≤ (hessP (a, b, c, d) : ℝ) := by exact_mod_cast hQ
          simp only [hessQ, hessP] at this; simpa [P] using this
        obtain ⟨hl, hu⟩ := abs_le.mp hQR; constructor <;> linarith
    have h2 : (P - -P) / (9 * (a : ℝ)) = (2 / 9 : ℝ) * (P / (a : ℝ)) := by ring
    have h3 : 0 ≤ P / (a : ℝ) := by positivity
    linarith
  have hbound2 : (S.card : ℝ) ≤ 2 + (Y : ℝ) / P ^ (3 / 2 : ℝ) := by
    let u : ℤ → ℝ := fun d =>
      (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) + (27 * (a : ℝ) ^ 2) * (d : ℝ)
    let Spos := S.filter fun d => 0 ≤ u d
    let Sneg := S.filter fun d => ¬ 0 ≤ u d
    have hcard_split : (S.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by
      exact_mod_cast (card_filter_add_not S (fun d => 0 ≤ u d)).symm
    set U : ℝ := 2 * P ^ (3 / 2 : ℝ)
    set L : ℝ := Real.sqrt (max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)))
    have hU_sq : U ^ 2 = 4 * P ^ 3 := by
      dsimp only [U]; rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hU_pos : 0 < U := mul_pos two_pos (Real.rpow_pos_of_pos hP_pos _)
    have hL_le_U : L ≤ U := by
      have hmax : max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)) ≤ U ^ 2 := by
        rw [hU_sq]; exact max_le (by positivity) (by nlinarith [sq_nonneg (a : ℝ)])
      have := Real.sqrt_le_sqrt hmax; rwa [Real.sqrt_sq hU_pos.le] at this
    have hdiff : U - L ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by
      by_cases h4 : 4 * P ^ 3 ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ)
      · have hL0 : L = 0 := by dsimp only [L]; rw [max_eq_left (by linarith), Real.sqrt_zero]
        rw [hL0, sub_zero, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * P ^ (3 / 2 : ℝ))]
        have hsq : U * (2 * P ^ (3 / 2 : ℝ)) = 4 * P ^ 3 := by dsimp only [U]; nlinarith [hU_sq]
        linarith
      · push Not at h4
        have hL_sq : L ^ 2 = 4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by
          dsimp only [L]; rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
        have hprod : (U - L) * (U + L) = 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by linarith [hU_sq, hL_sq]
        have hUL : 2 * P ^ (3 / 2 : ℝ) ≤ U + L := by dsimp only [U]; linarith [Real.sqrt_nonneg (max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)))]
        rw [le_div_iff₀ (by positivity)]; nlinarith [hL_le_U]
    have hu_bounds : ∀ d ∈ S, L ≤ |u d| ∧ |u d| ≤ U := by
      intro d hd
      obtain ⟨hdpos, hdle, _⟩ := hS d hd
      have hsyz := syzygy_raw (a : ℤ) b c d
      have huR : 27 * (a : ℝ) ^ 2 * (cubicDisc (a, b, c, d) : ℝ) + (u d) ^ 2 = 4 * P ^ 3 := by
        have h1 : ((27 * (a : ℤ) ^ 2 * cubicDisc (a, b, c, d) +
            (2 * b ^ 3 - 9 * (a : ℤ) * b * c + 27 * (a : ℤ) ^ 2 * d) ^ 2 : ℤ) : ℝ) =
            ((4 * (b ^ 2 - 3 * (a : ℤ) * c) ^ 3 : ℤ) : ℝ) := by exact_mod_cast hsyz
        push_cast at h1; dsimp only [u, P]; push_cast; linarith
      have hD_pos : (0 : ℝ) < (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hdpos
      have hD_le : (cubicDisc (a, b, c, d) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hdle
      have hu_sq_le : |u d| ^ 2 ≤ U ^ 2 := by rw [sq_abs, hU_sq]; nlinarith [sq_nonneg (a : ℝ)]
      have hu_sq_ge : max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)) ≤ (u d) ^ 2 :=
        max_le (sq_nonneg _) (by nlinarith [sq_nonneg (a : ℝ)])
      exact ⟨by simpa [L, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hu_sq_ge,
        by nlinarith [abs_nonneg (u d), hU_pos]⟩
    have hSpos : (Spos.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 :=
      card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
        L U (by positivity) hL_le_U Spos fun d hd => by
          obtain ⟨hdS, hnn⟩ := Finset.mem_filter.mp hd
          have hb := hu_bounds d hdS; rwa [abs_of_nonneg hnn] at hb
    have hSneg : (Sneg.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 := by
      have h := card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
        (-U) (-L) (by positivity) (by linarith) Sneg fun d hd => by
          obtain ⟨hdS, hlt⟩ := Finset.mem_filter.mp hd
          have hb := hu_bounds d hdS; rw [abs_of_neg (not_le.mp hlt)] at hb; constructor <;> linarith
      simpa [show -L - -U = U - L by ring] using h
    have hdiv_le : 2 * ((U - L) / (27 * (a : ℝ) ^ 2)) ≤ (Y : ℝ) / P ^ (3 / 2 : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 27 * (a : ℝ) ^ 2)
      have ha2_ne : (27 * (a : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
      have hP32_ne : P ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
      have h2 : 2 * ((27 * (a : ℝ) ^ 2 * (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ))) / (27 * (a : ℝ) ^ 2)) =
          (Y : ℝ) / P ^ (3 / 2 : ℝ) := by field_simp [ha2_ne, hP32_ne]
      linarith
    linarith
  exact (le_min hbound1 hbound2).trans_eq (by rw [min_add_add_left])

private lemma pos_bound_PartA (Y : ℕ) (hY : 1 ≤ Y) (ABC : Finset (ℕ × ℤ × ℤ))
    (hABC : ∀ t ∈ ABC, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ)) :
    2 * (ABC.card : ℝ) ≤ 60 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  let AB : Finset (ℕ × ℤ) := Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)
  have hmaps_ab : ∀ t ∈ ABC, (t.1, t.2.1) ∈ AB := fun t ht => by
    obtain ⟨h1, h2, h3, _, _⟩ := hABC t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hABC_card : (ABC.card : ℝ) = ∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps_ab
  have hfib_c : ∀ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ) ≤
      YR ^ (1 / 2 : ℝ) / (3 * (ab.1 : ℝ)) + 1 := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    let Fib := ABC.filter fun t => (t.1, t.2.1) = (a, b)
    let Sc := Fib.image fun t => t.2.2
    have hceq : Fib.card = Sc.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro t1 ht1 t2 ht2 hcc
      have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    change (Fib.card : ℝ) ≤ _; rw [hceq]
    have hlin := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-(YR ^ (1 / 2 : ℝ))) 0
      (by linarith) (by linarith [Real.rpow_nonneg hY_pos.le (1 / 2 : ℝ)]) Sc fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
        obtain ⟨htA, hEq⟩ := Finset.mem_filter.mp ht
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        obtain ⟨_, _, _, hP1, hPsq⟩ := hABC (a1, b1, c1) htA
        dsimp only at hP1 hPsq ⊢
        have hP1R : (1 : ℝ) ≤ (b1 : ℝ) ^ 2 - 3 * (a1 : ℝ) * (c1 : ℝ) := by exact_mod_cast hP1
        have hPsqR : (b1 : ℝ) ^ 2 - 3 * (a1 : ℝ) * (c1 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
          simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow] using hPsq
        constructor <;> linarith
    simpa [sub_neg_eq_add, zero_add] using hlin
  have hAB_sum : (∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ)) ≤
      ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) *
        ∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := by
    calc (∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ))
        ≤ ∑ ab ∈ AB, (YR ^ (1 / 2 : ℝ) / (3 * (ab.1 : ℝ)) + 1) := Finset.sum_le_sum hfib_c
      _ = ∑ a ∈ Finset.Icc 1 Amax, ∑ _b ∈ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ),
            (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := Finset.sum_product _ _ _
      _ = ∑ a ∈ Finset.Icc 1 Amax, ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) *
            (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hBcard : ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) ≤ 7 * YR ^ (1 / 4 : ℝ) := by
    have hnat : (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card = 2 * Bmax + 1 := by simp only [Int.card_Icc]; omega
    rw [hnat]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * YR ^ (1 / 4 : ℝ)), Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hAsum : (∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1)) ≤ 2 * YR ^ (3 / 4 : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _a ∈ Finset.Icc 1 Amax, (1 : ℝ)) ≤ YR ^ (1 / 4 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hAeq : Amax + 1 - 1 = Amax := by omega
      rw [hAeq]; exact Nat.floor_le (by positivity)
    have h2 : (∑ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ))) ≤ (2 / 3 : ℝ) * YR ^ (5 / 8 : ℝ) := by
      have hpt : ∀ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) ≤
          (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro a ha
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have hinv : (a : ℝ)⁻¹ ≤ (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one (a : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
        rw [show YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) = (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have hsum_a := sum_a_lt1_le Y hY (1 / 2 : ℝ) (by norm_num) (by norm_num)
      have hcomb : YR ^ (1 / 2 : ℝ) * YR ^ ((1 - 1 / 2 : ℝ) / 4) = YR ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc (∑ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)))
          ≤ ∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hpt
        _ = (YR ^ (1 / 2 : ℝ) / 3) * ∑ a ∈ Finset.Icc 1 Amax, (a : ℝ) ^ (-(1 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (YR ^ (1 / 2 : ℝ) / 3) * ((1 / (1 - 1 / 2 : ℝ)) * YR ^ ((1 - 1 / 2 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hsum_a (by positivity)
        _ = (2 / 3 : ℝ) * (YR ^ (1 / 2 : ℝ) * YR ^ ((1 - 1 / 2 : ℝ) / 4)) := by ring
        _ = (2 / 3 : ℝ) * YR ^ (5 / 8 : ℝ) := by rw [hcomb]
    have hp1 : YR ^ (1 / 4 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hp2 : YR ^ (5 / 8 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hprod : (7 * YR ^ (1 / 4 : ℝ)) * (2 * YR ^ (3 / 4 : ℝ)) = 14 * YR := by
    calc (7 * YR ^ (1 / 4 : ℝ)) * (2 * YR ^ (3 / 4 : ℝ)) = 14 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
      _ = 14 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
  have hAB_le : (ABC.card : ℝ) ≤ 14 * YR := by
    rw [hABC_card]
    exact hAB_sum.trans ((mul_le_mul hBcard hAsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq hprod)
  linarith

private lemma pos_bound_PartB1 (Y : ℕ) (hY : 1 ≤ Y) (T1 : Finset (ℕ × ℤ × ℤ))
    (hT1 : ∀ t ∈ T1, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      (t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ)) :
    (∑ t ∈ T1, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤ 1000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB1 : Finset (ℕ × ℤ) := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => (ab.2.natAbs : ℝ) ≤ 6 * (ab.1 : ℝ) + 2 * (ab.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
  have hmaps1 : ∀ t ∈ T1, (t.1, t.2.1) ∈ AB1 := fun t ht => by
    obtain ⟨h1, h2, h3, _, h5⟩ := hT1 t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h5⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps1]
  have hfib1 : ∀ ab ∈ AB1,
      (∑ t ∈ T1.filter (fun t => (t.1, t.2.1) = ab),
        min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
        3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    let Fib := T1.filter fun t => (t.1, t.2.1) = (a, b)
    let Sc := Fib.image fun t => t.2.2
    have hinj : Set.InjOn (fun t : ℕ × ℤ × ℤ => t.2.2) (Fib : Set _) := by
      intro t1 ht1 t2 ht2 hcc
      have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    have heq_sum :
        (∑ t ∈ Fib, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) =
        ∑ c ∈ Sc, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
          (YR / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases t with ⟨a1, b1, c1⟩
      rcases Prod.mk.inj (Finset.mem_filter.mp ht).2 with ⟨rfl, rfl⟩; rfl
    change (∑ t ∈ Fib, _) ≤ _; rw [heq_sum]
    refine sum_c_pos_case1 Y hY a ha1 b Sc fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
    obtain ⟨htT1, hEq⟩ := Finset.mem_filter.mp ht
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact (hT1 (a1, b1, c1) htT1).2.2.2.1
  refine (Finset.sum_le_sum hfib1).trans ?_
  have hmaps_a : ∀ ab ∈ AB1, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_b : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB1.filter (fun ab => ab.1 = a),
        (16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
          3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)))) ≤
      306 * YR ^ (3 / 4 : ℝ) + 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) +
        12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have hconst : (∑ ab ∈ AB1.filter (fun ab => ab.1 = a),
        (16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
          3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)))) =
        ((AB1.filter (fun ab => ab.1 = a)).card : ℝ) *
          (16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
            3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by
      calc (∑ ab ∈ AB1.filter (fun ab => ab.1 = a), _)
          = ∑ _ab ∈ AB1.filter (fun ab => ab.1 = a), _ :=
            Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_b : ((AB1.filter (fun ab => ab.1 = a)).card : ℝ) ≤
        13 * (a : ℝ) + 4 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) := by
      set L : ℝ := 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
      let Sb := (AB1.filter fun ab => ab.1 = a).image Prod.snd
      have hceq : (AB1.filter fun ab => ab.1 = a).card = Sb.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro x hx y hy heq
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq
      rw [hceq]
      have h1 := card_int_in_interval_le (-L) L (neg_le_self (by positivity : (0 : ℝ) ≤ L)) Sb fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
        obtain ⟨hAB1, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
        have hL := (Finset.mem_filter.mp hAB1).2
        have habs : |(b1 : ℝ)| ≤ L := by rw [← natAbs_cast_real]; exact hL
        exact abs_le.mp habs
      dsimp only [L] at h1; linarith
    have ha13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 12 : ℝ) := by
      have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
    have ht1 : (a : ℝ) ≤ YR ^ (3 / 4 : ℝ) := ha_le.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have ht2 : (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right ha13 (by positivity : (0 : ℝ) ≤ YR ^ (1 / 6 : ℝ))
      rw [← Real.rpow_add hY_pos] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have ht3 : (a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 : (a : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) = (a : ℝ) ^ (2 / 5 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have h2 : (a : ℝ) ^ (2 / 5 : ℝ) ≤ YR ^ (1 / 10 : ℝ) := by
        have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
        rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      calc (a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
          = YR ^ (2 / 5 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
        _ = YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (2 / 5 : ℝ) := by rw [h1]
        _ ≤ YR ^ (2 / 5 : ℝ) * YR ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = YR ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        _ ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have ht4 : ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
        (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add ha_pos]
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one ha1R (by norm_num)).trans_eq (Real.one_rpow _)
      calc ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
          = (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 5 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
        _ ≤ (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 5 : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = YR ^ (17 / 30 : ℝ) := by rw [mul_one, ← Real.rpow_add hY_pos]; congr 1; norm_num
        _ ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have ht5 : (a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h1 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      calc (a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
          = YR ^ (4 / 5 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [h1]
    have ht6 : ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
        (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
      have h1 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have h2 : YR ^ (1 / 6 : ℝ) * YR ^ (4 / 5 : ℝ) = YR ^ (29 / 30 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
          = (YR ^ (1 / 6 : ℝ) * YR ^ (4 / 5 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by rw [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hcard_b (by positivity : (0 : ℝ) ≤ 16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
      3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
    have hexp :
        (13 * (a : ℝ) + 4 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
          (16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
            3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        208 * (a : ℝ) + 64 * ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) +
          26 * ((a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))) +
          8 * (((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))) +
          39 * ((a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))) +
          12 * (((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))) := by ring
    rw [hexp, ht5, ht6] at hmul; linarith
  have hS1 : (∑ _a ∈ Finset.Icc 1 Amax, 306 * YR ^ (3 / 4 : ℝ)) ≤ 306 * YR := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hAeq : Amax + 1 - 1 = Amax := by omega
    rw [hAeq]
    have h1 := mul_le_mul_of_nonneg_right hAfl (by positivity : (0 : ℝ) ≤ 306 * YR ^ (3 / 4 : ℝ))
    have h2 : YR ^ (1 / 4 : ℝ) * (306 * YR ^ (3 / 4 : ℝ)) = 306 * YR := by
      calc YR ^ (1 / 4 : ℝ) * (306 * YR ^ (3 / 4 : ℝ)) = 306 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
        _ = 306 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 60 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 39 * YR ^ (4 / 5 : ℝ))
    have h2 : 39 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = (195 / 4 : ℝ) * YR := by
      have hY1' : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 39 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (39 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = (195 / 4 : ℝ) * YR := by rw [hY1']; norm_num
    linarith
  have hS3 : (∑ a ∈ Finset.Icc 1 Amax, 12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) ≤ 100 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (13 / 15 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 12 * YR ^ (29 / 30 : ℝ))
    have h2 : 12 * YR ^ (29 / 30 : ℝ) * ((1 / (1 - 13 / 15 : ℝ)) * YR ^ ((1 - 13 / 15 : ℝ) / 4)) = 90 * YR := by
      have hY1' : YR ^ (29 / 30 : ℝ) * YR ^ ((1 - 13 / 15 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 12 * YR ^ (29 / 30 : ℝ) * ((1 / (1 - 13 / 15 : ℝ)) * YR ^ ((1 - 13 / 15 : ℝ) / 4))
          = (12 * (1 / (1 - 13 / 15 : ℝ))) * (YR ^ (29 / 30 : ℝ) * YR ^ ((1 - 13 / 15 : ℝ) / 4)) := by ring
        _ = 90 * YR := by rw [hY1']; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB1.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (306 * YR ^ (3 / 4 : ℝ) +
          39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) +
          12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) := Finset.sum_le_sum hfib_b
    _ = (∑ _a ∈ Finset.Icc 1 Amax, 306 * YR ^ (3 / 4 : ℝ)) +
        (∑ a ∈ Finset.Icc 1 Amax, 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 1000 * YR := by linarith

private lemma pos_bound_PartB2_fib (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha1 : 1 ≤ a) (b : ℤ)
    (hk_gt : 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) < (b.natAbs : ℝ))
    (Fib : Finset (ℕ × ℤ × ℤ))
    (hFib : ∀ t ∈ Fib, (t.1, t.2.1) = (a, b) ∧ 1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ∃ d : ℤ, 0 < cubicDisc (t.1, t.2.1, t.2.2, d) ∧ cubicDisc (t.1, t.2.1, t.2.2, d) ≤ (Y : ℤ) ∧
        |hessQ (t.1, t.2.1, t.2.2, d)| ≤ hessP (t.1, t.2.1, t.2.2, d)) :
    (∑ t ∈ Fib,
      min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
    (if (b.natAbs : ℝ) ≤ ((a : ℝ) * (Y : ℝ)) ^ (1 / 5 : ℝ) then
        168 * (Y : ℝ) * (b.natAbs : ℝ) ^ (-2 : ℝ)
      else
        24 * (Y : ℝ) * (b.natAbs : ℝ) ^ (-2 : ℝ) +
          288 * (a : ℝ) * (Y : ℝ) ^ 2 * (b.natAbs : ℝ) ^ (-7 : ℝ)) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set k : ℕ := b.natAbs
  have hk_gt_6a : 6 * (a : ℝ) < (k : ℝ) := by linarith [show 0 ≤ 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) by positivity]
  have hk_gt_2 : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) < (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hk6_gt : 64 * (a : ℝ) ^ 2 * YR ≤ (k : ℝ) ^ 6 := by
    have h1 := pow_le_pow_left₀ (by positivity) hk_gt_2.le 6
    have h2 : (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ 6 = 64 * (a : ℝ) ^ 2 * YR := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 3 : ℝ)) 6,
        ← Real.rpow_mul ha_pos.le, ← Real.rpow_natCast (YR ^ (1 / 6 : ℝ)) 6,
        ← Real.rpow_mul hY_pos.le]; norm_num
    linarith
  set B : ℝ := (k : ℝ) + (3 / 2 : ℝ) * (a : ℝ)
  have hP_bounds : ∀ t ∈ Fib,
      ((k : ℝ) - (3 / 2 : ℝ) * (a : ℝ)) ^ 2 ≤ ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ B ^ 2 + 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 ∧
      (k : ℝ) ^ 2 / 4 ≤ ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    rintro ⟨a1, b1, c1⟩ ht
    obtain ⟨htEq, hP1, df, hdpos, hdle, hQP⟩ := hFib (a1, b1, c1) ht
    rcases Prod.mk.inj htEq with ⟨rfl, rfl⟩
    dsimp only at hP1 hdpos hdle hQP ⊢
    set P : ℝ := ((b1 ^ 2 - 3 * (a1 : ℤ) * c1 : ℤ) : ℝ)
    have hP_pos : 0 < P := by dsimp only [P]; exact_mod_cast (by omega : (0 : ℤ) < b1 ^ 2 - 3 * (a1 : ℤ) * c1)
    have hsyz : 27 * (a1 : ℝ) ^ 2 * (cubicDisc (a1, b1, c1, df) : ℝ) +
        (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)) ^ 2 = 4 * P ^ 3 := by
      have h := syzygy_identity (a1, b1, c1, df)
      have hR : ((27 * (a1 : ℤ) ^ 2 * cubicDisc (a1, b1, c1, df) +
          (2 * b1 * hessP (a1, b1, c1, df) - 3 * (a1 : ℤ) * hessQ (a1, b1, c1, df)) ^ 2 : ℤ) : ℝ) =
          ((4 * hessP (a1, b1, c1, df) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hR; exact hR
    have hQ_le : |(hessQ (a1, b1, c1, df) : ℝ)| ≤ P := by
      dsimp only [P]; rw [← Int.cast_abs]; exact_mod_cast hQP
    have hb_abs : |(b1 : ℝ)| = (k : ℝ) := (natAbs_cast_real b1).symm
    have hP_lo : ((k : ℝ) - (3 / 2 : ℝ) * (a1 : ℝ)) ^ 2 ≤ P := by
      have hdR : (0 : ℝ) < (cubicDisc (a1, b1, c1, df) : ℝ) := by exact_mod_cast hdpos
      have hu2 : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ^ 2 ≤ (2 * P ^ (3 / 2 : ℝ)) ^ 2 := by
        have hsq : (2 * P ^ (3 / 2 : ℝ)) ^ 2 = 4 * P ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
        rw [sq_abs, hsq]; nlinarith [sq_nonneg (a1 : ℝ)]
      have hu_le : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 2 * P ^ (3 / 2 : ℝ) := by
        nlinarith [abs_nonneg (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)),
          Real.rpow_nonneg hP_pos.le (3 / 2 : ℝ)]
      have htri : 2 * (k : ℝ) * P ≤ 2 * P ^ (3 / 2 : ℝ) + 3 * (a1 : ℝ) * P := by
        have h1 := abs_add_le (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
          (3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
        rw [sub_add_cancel, abs_mul, abs_mul, abs_of_pos two_pos, hb_abs, abs_of_pos hP_pos] at h1
        have h2 : |3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 3 * (a1 : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left hQ_le (by positivity)
        linarith
      have hP32 : P ^ (3 / 2 : ℝ) = P ^ (1 / 2 : ℝ) * P := by
        conv_rhs => rhs; rw [← Real.rpow_one P]
        rw [← Real.rpow_add hP_pos]; congr 1; norm_num
      rw [hP32] at htri
      have hsqP : (k : ℝ) - (3 / 2 : ℝ) * (a1 : ℝ) ≤ P ^ (1 / 2 : ℝ) := by nlinarith only [htri, hP_pos]
      have h1 := pow_le_pow_left₀ (by linarith only [hk_gt_6a]) hsqP 2
      have h2 : (P ^ (1 / 2 : ℝ)) ^ 2 = P := by
        rw [← Real.rpow_natCast (P ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
      linarith only [h1, h2]
    have hP_k4 : (k : ℝ) ^ 2 / 4 ≤ P := by nlinarith only [hP_lo, hk_gt_6a, ha_pos]
    have hP_hi : P ≤ B ^ 2 + 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 := by
      have hdR : (cubicDisc (a1, b1, c1, df) : ℝ) ≤ YR := by dsimp only [YR]; exact_mod_cast hdle
      have hu_abs : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 2 * B * P := by
        have h1 := abs_sub (2 * (b1 : ℝ) * P) (3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
        have h1a : |2 * (b1 : ℝ) * P| = 2 * (k : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, hb_abs, abs_of_pos hP_pos]
        have h1b : |3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 3 * (a1 : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left hQ_le (by positivity)
        dsimp only [B]; linarith only [h1, h1a, h1b]
      have hu_sq : (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)) ^ 2 ≤ (2 * B * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h4P2 : 4 * P ^ 2 * (P - B ^ 2) ≤ 27 * (a1 : ℝ) ^ 2 * YR := by
        nlinarith only [hsyz, hu_sq, hdR, sq_nonneg (a1 : ℝ)]
      have hP2_ge : (k : ℝ) ^ 4 / 16 ≤ P ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hP_k4 2; linarith only [this]
      by_cases hPB : P ≤ B ^ 2
      · linarith only [hPB, show 0 ≤ 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 by positivity]
      · push Not at hPB
        have hmul : ((k : ℝ) ^ 4 / 4) * (P - B ^ 2) ≤ 27 * (a1 : ℝ) ^ 2 * YR := by
          nlinarith only [h4P2, hP2_ge, hPB]
        have hdiv : P - B ^ 2 ≤ 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 := by
          rw [le_div_iff₀ (by positivity)]; linarith only [hmul]
        linarith only [hdiv]
    have hP_4k2 : P ≤ 4 * (k : ℝ) ^ 2 := by
      have hB_le : B ≤ (5 / 4 : ℝ) * (k : ℝ) := by dsimp only [B]; linarith only [hk_gt_6a]
      have hB2 : B ^ 2 ≤ (25 / 16 : ℝ) * (k : ℝ) ^ 2 := by
        have hBnn : 0 ≤ B := by dsimp only [B]; positivity
        nlinarith only [hB_le, hBnn, hk_pos]
      have htail : 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 ≤ 2 * (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hk6_gt, show (0 : ℝ) ≤ (a1 : ℝ) ^ 2 * YR by positivity]
      linarith only [hP_hi, hB2, htail, sq_nonneg (k : ℝ)]
    exact ⟨hP_lo, hP_hi, hP_k4, hP_4k2⟩
  have hFib_card : (Fib.card : ℝ) ≤ 3 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4 := by
    let Sc := Fib.image fun t => t.2.2
    have hceq : Fib.card = Sc.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro t1 ht1 t2 ht2 hcc
      have h1 := (hFib t1 ht1).1; have h2 := (hFib t2 ht2).1
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    rw [hceq]
    set LoP : ℝ := ((k : ℝ) - (3 / 2 : ℝ) * (a : ℝ)) ^ 2
    set HiP : ℝ := B ^ 2 + 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4
    have hLoHi : LoP ≤ HiP := by
      have h1 : LoP ≤ B ^ 2 := by dsimp only [LoP, B]; nlinarith
      linarith [show 0 ≤ 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 by positivity]
    have hlin := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-HiP) (-LoP)
      (by linarith) (by linarith) Sc fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
        rcases Prod.mk.inj (hFib (a1, b1, c1) ht).1 with ⟨rfl, rfl⟩
        obtain ⟨hlo, hhi, _, _⟩ := hP_bounds (a1, b1, c1) ht
        dsimp only at hlo hhi ⊢
        have hcast : ((b1 ^ 2 - 3 * (a1 : ℤ) * c1 : ℤ) : ℝ) = (b1 ^ 2 : ℝ) - 3 * (a1 : ℝ) * (c1 : ℝ) := by push_cast; ring
        rw [hcast] at hlo hhi; constructor <;> linarith
    have hdiff : (-LoP - -HiP) / (3 * (a : ℝ)) = 2 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4 := by
      dsimp only [LoP, HiP, B]
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'; have hk4_ne : (k : ℝ) ^ 4 ≠ 0 := (pow_pos hk_pos 4).ne'
      field_simp [ha_ne, hk4_ne]; ring
    linarith
  have hpt2 : ∀ t ∈ Fib,
      min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
      min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by
    rintro ⟨a1, b1, c1⟩ ht
    rcases Prod.mk.inj (hFib (a1, b1, c1) ht).1 with ⟨rfl, rfl⟩
    obtain ⟨_, _, hk4, h4k2⟩ := hP_bounds (a1, b1, c1) ht
    dsimp only at hk4 h4k2 ⊢
    refine min_le_min (div_le_div_of_nonneg_right h4k2 ha_pos.le) ?_
    have h1 := Real.rpow_le_rpow (by positivity) hk4 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h2 : ((k : ℝ) ^ 2 / 4) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 3 / 8 := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le]
      have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h4]; norm_num
    rw [h2] at h1
    have hdiv := div_le_div_of_nonneg_left hY_pos.le (by positivity : (0 : ℝ) < (k : ℝ) ^ 3 / 8) h1
    have hrew : YR / ((k : ℝ) ^ 3 / 8) = 8 * YR / (k : ℝ) ^ 3 := by ring
    linarith
  have hsum_fib : (∑ t ∈ Fib, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      (3 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4) *
        min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by
    calc (∑ t ∈ Fib, min _ _)
        ≤ ∑ _t ∈ Fib, min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := Finset.sum_le_sum hpt2
      _ = (Fib.card : ℝ) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hFib_card (le_min (by positivity) (by positivity))
  have hk_neg2 : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
  have hk_neg7 : (k : ℝ) ^ (-7 : ℝ) = ((k : ℝ) ^ 7)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
  have hne_k : (k : ℝ) ≠ 0 := hk_pos.ne'; have hne_a : (a : ℝ) ≠ 0 := ha_pos.ne'
  change (∑ t ∈ Fib, _) ≤ _
  split_ifs
  · have hpart1 : (3 * (k : ℝ)) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
      have h2 : 3 * (k : ℝ) * (8 * YR / (k : ℝ) ^ 3) = 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k]; ring
      linarith
    have hpart2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 144 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 36 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      have h2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) = 144 * YR * (k : ℝ) ^ (-2 : ℝ) := by
        rw [hk_neg2]; field_simp [hne_k, hne_a]; ring
      linarith
    linarith
  · have hpart1 : (3 * (k : ℝ)) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
      have h2 : 3 * (k : ℝ) * (8 * YR / (k : ℝ) ^ 3) = 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k]; ring
      linarith
    have hpart2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 36 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      have h2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (8 * YR / (k : ℝ) ^ 3) = 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by
        rw [hk_neg7]; field_simp [hne_k]; ring
      linarith
    linarith

private lemma pos_bound_PartB2 (Y : ℕ) (hY : 1 ≤ Y) (T2 : Finset (ℕ × ℤ × ℤ))
    (hT2 : ∀ t ∈ T2, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ¬ ((t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ)) ∧
      ∃ d : ℤ, 0 < cubicDisc (t.1, t.2.1, t.2.2, d) ∧ cubicDisc (t.1, t.2.1, t.2.2, d) ≤ (Y : ℤ) ∧
        |hessQ (t.1, t.2.1, t.2.2, d)| ≤ hessP (t.1, t.2.1, t.2.2, d)) :
    (∑ t ∈ T2, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤ 1800 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  let AB2 : Finset (ℕ × ℤ) := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => ¬ ((ab.2.natAbs : ℝ) ≤ 6 * (ab.1 : ℝ) + 2 * (ab.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ))
  have hmaps2 : ∀ t ∈ T2, (t.1, t.2.1) ∈ AB2 := fun t ht => by
    obtain ⟨h1, h2, h3, _, h5, _⟩ := hT2 t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h5⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps2]
  have hfib2 : ∀ ab ∈ AB2,
      (∑ t ∈ T2.filter (fun t => (t.1, t.2.1) = ab),
        min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
          168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
        else
          24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
            288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have hk_gt : 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) < (b.natAbs : ℝ) :=
      lt_of_not_ge (Finset.mem_filter.mp hab).2
    exact pos_bound_PartB2_fib Y hY a ha1 b hk_gt (T2.filter fun t => (t.1, t.2.1) = (a, b)) fun t ht => by
      obtain ⟨htT2, htEq⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, hP1, _, hd⟩ := hT2 t htT2
      exact ⟨htEq, hP1, hd⟩
  refine (Finset.sum_le_sum hfib2).trans ?_
  have hmaps_a : ∀ ab ∈ AB2, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB2.filter (fun ab => ab.1 = a),
        (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
            168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
          else
            24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
              288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ))) ≤
      336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    set K0 : ℕ := max 1 (Nat.ceil (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)))
    set K1 : ℕ := max 1 (Nat.ceil (((a : ℝ) * YR) ^ (1 / 5 : ℝ)))
    let Fa := AB2.filter fun ab => ab.1 = a
    have hsplit_pt : ∀ ab ∈ Fa,
        (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
            168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
          else
            24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
              288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ)) ≤
        168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
          (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
            288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0) := by
      intro ab hab; rw [(Finset.mem_filter.mp hab).2]
      split_ifs; · linarith
      · linarith [show 0 ≤ YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) by positivity]
    have hfold : ∀ (M : ℕ) (Ssub : Finset (ℕ × ℤ)) (g : ℕ → ℝ),
        (∀ k, 0 ≤ g k) → (∀ ab ∈ Ssub, ab ∈ Fa ∧ M ≤ ab.2.natAbs) →
        (∑ ab ∈ Ssub, g ab.2.natAbs) ≤ 2 * ∑ k ∈ Finset.Icc M Bmax, g k := by
      intro M Ssub g hg hSsub
      have hmaps_k : ∀ ab ∈ Ssub, ab.2.natAbs ∈ Finset.Icc M Bmax := by
        intro ab hab; obtain ⟨hFa, hM⟩ := hSsub ab hab
        have hbI := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFa).1).1).2
        have := Finset.mem_Icc.mp hbI; exact Finset.mem_Icc.mpr ⟨hM, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℤ => ab.2.natAbs) hmaps_k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hconst : (∑ ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g ab.2.natAbs) =
          ((Ssub.filter (fun ab => ab.2.natAbs = k)).card : ℝ) * g k := by
        calc (∑ ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g ab.2.natAbs)
            = ∑ _ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g k :=
              Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]; refine mul_le_mul_of_nonneg_right ?_ (hg k)
      have hsub2 : Ssub.filter (fun ab => ab.2.natAbs = k) ⊆ {(a, (k : ℤ)), (a, -(k : ℤ))} := by
        rintro ⟨a1, b1⟩ hmem; obtain ⟨hS, hkEq⟩ := Finset.mem_filter.mp hmem
        have haEq : a1 = a := (Finset.mem_filter.mp (hSsub (a1, b1) hS).1).2; subst haEq
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
        rcases Int.natAbs_eq b1 with hpos | hneg
        · left; omega
        · right; omega
      have hcard2 : (Ssub.filter (fun ab => ab.2.natAbs = k)).card ≤ 2 :=
        (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
      exact_mod_cast hcard2
    have hPart1 : (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)) ≤
        336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hK0_mem : ∀ ab ∈ Fa, ab ∈ Fa ∧ K0 ≤ ab.2.natAbs := by
        intro ab hab; refine ⟨hab, ?_⟩
        have hgt := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
        rw [(Finset.mem_filter.mp hab).2] at hgt
        have h1 : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ (ab.2.natAbs : ℝ) := by linarith
        have h3 : 1 ≤ ab.2.natAbs := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
          have : (0 : ℝ) < (ab.2.natAbs : ℝ) := by linarith [show 0 ≤ 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) by positivity]
          exact_mod_cast this
        exact max_le h3 (Nat.ceil_le.mpr h1)
      have h1 := hfold K0 Fa (fun k => 168 * YR * (k : ℝ) ^ (-2 : ℝ)) (fun _ => by positivity) hK0_mem
      have h2 := sum_rpow_neg_tail_le 2 (by norm_num) K0 Bmax (le_max_left _ _)
      have hK0_ge : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ (K0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hK0_inv : (K0 : ℝ) ^ (1 - 2 : ℝ) ≤ (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ) := by
        norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ (by positivity) hK0_ge
      have hcomb : 2 * (168 * YR * (2 * (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ))) =
          336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg_one, mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hY_pos.le]
        have hY56 : YR * YR ^ (-(1 / 6 : ℝ)) = YR ^ (5 / 6 : ℝ) := by
          nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 2 * (168 * YR * (2 * ((2 : ℝ)⁻¹ * (a : ℝ) ^ (-(1 / 3 : ℝ)) * YR ^ (-(1 / 6 : ℝ)))))
            = 336 * (YR * YR ^ (-(1 / 6 : ℝ))) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
          _ = 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56]
      have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
      rw [h21] at h2
      calc (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ))
          ≤ 2 * ∑ k ∈ Finset.Icc K0 Bmax, 168 * YR * (k : ℝ) ^ (-2 : ℝ) := h1
        _ = 2 * (168 * YR * ∑ k ∈ Finset.Icc K0 Bmax, (k : ℝ) ^ (-2 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (168 * YR * (2 * (K0 : ℝ) ^ (1 - 2 : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
        _ ≤ 2 * (168 * YR * (2 * (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK0_inv (by norm_num)) (by positivity)) (by norm_num)
        _ = 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hcomb
    have hPart2 : (∑ ab ∈ Fa,
        (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
          288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0)) ≤
        672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [← Finset.sum_filter]
      let Fa2 := Fa.filter fun ab => ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ))
      have hK1_mem : ∀ ab ∈ Fa2, ab ∈ Fa ∧ K1 ≤ ab.2.natAbs := by
        intro ab hab; obtain ⟨hFa, hgt⟩ := Finset.mem_filter.mp hab
        have hgt' := lt_of_not_ge hgt
        refine ⟨hFa, max_le ?_ (Nat.ceil_le.mpr hgt'.le)⟩
        have h1 : (1 : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ) := by
          have : (1 : ℝ) ≤ (a : ℝ) * YR := by
            have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            have hY1R : (1 : ℝ) ≤ YR := by dsimp only [YR]; exact_mod_cast hY
            nlinarith
          exact Real.one_le_rpow this (by norm_num)
        exact_mod_cast (by linarith : (0 : ℝ) < (ab.2.natAbs : ℝ))
      have h1 := hfold K1 Fa2 (fun k => 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ)) (fun _ => by positivity) hK1_mem
      have h2 := sum_rpow_neg_tail_le 7 (by norm_num) K1 Bmax (le_max_left _ _)
      have hK1_ge : ((a : ℝ) * YR) ^ (1 / 5 : ℝ) ≤ (K1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hK1_pow : (K1 : ℝ) ^ (1 - 7 : ℝ) ≤ ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)) := by
        have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) hK1_ge (by norm_num : (-6 : ℝ) ≤ 0)
        rw [← Real.rpow_mul (by positivity)] at h3
        have h17 : (1 : ℝ) - 7 = -6 := by norm_num
        have h56 : (1 / 5 : ℝ) * -6 = -(6 / 5 : ℝ) := by norm_num
        rw [h17]; rwa [h56] at h3
      have hcomb : 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)))) =
          672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [Real.mul_rpow ha_pos.le hY_pos.le]
        have ha15 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
        have hY45 : YR ^ 2 * YR ^ (-(6 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_natCast YR 2, ← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) ^ (-(6 / 5 : ℝ)) * YR ^ (-(6 / 5 : ℝ)))))
            = (2 * 288 * (7 / (7 - 1 : ℝ))) * (YR ^ 2 * YR ^ (-(6 / 5 : ℝ))) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
          _ = 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45, ha15]; norm_num
      calc (∑ ab ∈ Fa2, 288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ))
          ≤ 2 * ∑ k ∈ Finset.Icc K1 Bmax, 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := h1
        _ = 2 * (288 * (a : ℝ) * YR ^ 2 * ∑ k ∈ Finset.Icc K1 Bmax, (k : ℝ) ^ (-7 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * (K1 : ℝ) ^ (1 - 7 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
        _ ≤ 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1_pow (by norm_num)) (by positivity)) (by norm_num)
        _ = 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
    calc (∑ ab ∈ Fa, _)
        ≤ ∑ ab ∈ Fa, (168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
            (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
              288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0)) := Finset.sum_le_sum hsplit_pt
      _ = (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)) +
          (∑ ab ∈ Fa, if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
            288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  have hS1 : (∑ a ∈ Finset.Icc 1 Amax, 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 600 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 336 * YR ^ (5 / 6 : ℝ))
    have h2 : 336 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) = 504 * YR := by
      have hY1' : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 336 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
          = (336 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
        _ = 504 * YR := by rw [hY1']; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 900 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 672 * YR ^ (4 / 5 : ℝ))
    have h2 : 672 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = 840 * YR := by
      have hY1' : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 672 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (672 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = 840 * YR := by rw [hY1']; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB2.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
          672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_le_sum hfib_a
    _ = (∑ a ∈ Finset.Icc 1 Amax, 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_add_distrib
    _ ≤ 1800 * YR := by linarith

theorem main_H2 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H2 := by
  classical
  refine ⟨3000, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) ^ 2 + 1
  set Dbound : ℤ := (Bmax : ℤ) * Cbound + (Y : ℤ) + 1
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (Amax : ℤ) ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)) ×ˢ
      (Finset.Icc (-Cbound) Cbound ×ˢ Finset.Icc (-Dbound) Dbound)).map
      ⟨fun x => (x.1.1, x.1.2, x.2.1, x.2.2), fun x y h => by
        rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  let Red : Finset (ℤ × ℤ × ℤ × ℤ) := box.filter fun f =>
    1 ≤ f.1 ∧ 0 < cubicDisc f ∧ cubicDisc f ≤ (Y : ℤ) ∧ |hessQ f| ≤ hessP f ∧ hessP f ≤ hessR f
  have hred_mem : ∀ f : ℤ × ℤ × ℤ × ℤ, 1 ≤ f.1 → 0 < cubicDisc f → cubicDisc f ≤ (Y : ℤ) →
      |hessQ f| ≤ hessP f → hessP f ≤ hessR f → f ∈ Red := by
    rintro ⟨a, b, c, d⟩ ha hdpos hdle hQP hPR
    dsimp only at ha
    set P : ℤ := hessP (a, b, c, d); set Q : ℤ := hessQ (a, b, c, d)
    set R : ℤ := hessR (a, b, c, d); set D : ℤ := cubicDisc (a, b, c, d)
    have h4PR : 4 * P * R - Q ^ 2 = 3 * D := hess_disc_identity (a, b, c, d)
    have hP_nn : 0 ≤ P := (abs_nonneg Q).trans hQP
    have hQ2 : Q ^ 2 ≤ P ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hP_nn] using hQP)
    have h3P2 : 3 * P ^ 2 ≤ 3 * D := by nlinarith
    have hP_pos : 1 ≤ P := by
      by_contra h0; have hP0 : P = 0 := by omega
      have hQ0 : Q = 0 := abs_nonpos_iff.mp (by simpa [hP0] using hQP)
      rw [hP0, hQ0] at h4PR; omega
    have hP2_le : P ^ 2 ≤ (Y : ℤ) := by nlinarith
    have hP_le_sqrt : (P : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
      have h1 : (P : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hP2_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hsyz : 27 * a ^ 2 * D + (2 * b * P - 3 * a * Q) ^ 2 = 4 * P ^ 3 := syzygy_identity (a, b, c, d)
    have h27a2 : 27 * a ^ 2 ≤ 4 * P := by
      have h1 : 27 * a ^ 2 * P ^ 2 ≤ 27 * a ^ 2 * D := by nlinarith
      have h2 : 27 * a ^ 2 * P ^ 2 ≤ 4 * P ^ 3 := by nlinarith [sq_nonneg (2 * b * P - 3 * a * Q)]
      nlinarith
    have ha4 : a ^ 4 ≤ (Y : ℤ) := by nlinarith
    have ha_le : a ≤ (Amax : ℤ) := by
      have ha_r : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := by
        have h1 : (a : ℝ) ^ (4 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast ha4
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
      have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_r)
      omega
    have hb_le : |(b : ℝ)| ≤ 3 * YR ^ (1 / 4 : ℝ) := by
      have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hu2 : |2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)| ^ 2 ≤ (2 * (P : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        have h1 : ((2 * b * P - 3 * a * Q : ℤ) : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 3 := by
          have : (2 * b * P - 3 * a * Q) ^ 2 ≤ 4 * P ^ 3 := by nlinarith
          exact_mod_cast this
        have h2 : (2 * (P : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_posR.le]; norm_num
        rw [sq_abs]; push_cast at h1; linarith
      have hu_abs : |2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)| ≤ 2 * (P : ℝ) ^ (3 / 2 : ℝ) := by
        nlinarith [abs_nonneg (2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)), Real.rpow_nonneg hP_posR.le (3 / 2 : ℝ)]
      have htri : 2 * |(b : ℝ)| * (P : ℝ) ≤ 2 * (P : ℝ) ^ (3 / 2 : ℝ) + 3 * (a : ℝ) * (P : ℝ) := by
        have h1 := abs_add_le (2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)) (3 * (a : ℝ) * (Q : ℝ))
        rw [sub_add_cancel, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hP_posR] at h1
        have hQR : |(Q : ℝ)| ≤ (P : ℝ) := by exact_mod_cast hQP
        have h2 : |3 * (a : ℝ) * (Q : ℝ)| ≤ 3 * (a : ℝ) * (P : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by exact_mod_cast (by omega : 0 < a))]
          exact mul_le_mul_of_nonneg_left hQR (by positivity)
        linarith
      have hP32 : (P : ℝ) ^ (3 / 2 : ℝ) = (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_add hP_posR]; congr 1; norm_num
      rw [hP32] at htri
      have hb_P : |(b : ℝ)| ≤ (P : ℝ) ^ (1 / 2 : ℝ) + (3 / 2 : ℝ) * (a : ℝ) := by nlinarith only [htri, hP_posR]
      have hP12 : (P : ℝ) ^ (1 / 2 : ℝ) ≤ YR ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow hP_posR.le hP_le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul hY_pos.le] at h1; norm_num at h1; exact h1
      have ha_r : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast ha_le : (a : ℝ) ≤ (Amax : ℝ)).trans (Nat.floor_le (by positivity))
      linarith only [hb_P, hP12, ha_r, Real.rpow_nonneg hY_pos.le (1 / 4 : ℝ)]
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hb_abs_int : |b| ≤ (Bmax : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat
    have hb_Icc : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) := abs_le.mp hb_abs_int
    have hc_bound : -Cbound ≤ c ∧ c ≤ Cbound := by
      have h3ac : 3 * a * c = b ^ 2 - P := by dsimp only [P, hessP]; ring
      have hb2 : b ^ 2 ≤ (Bmax : ℤ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg b) hb_abs_int 2
      have hP_leY : P ≤ (Y : ℤ) := by nlinarith only [hP_pos, hP2_le]
      have hlow : -((Y : ℤ)) ≤ 3 * a * c := by nlinarith only [h3ac, hP_leY, sq_nonneg b]
      have hhi : 3 * a * c ≤ (Bmax : ℤ) ^ 2 := by linarith only [h3ac, hb2, hP_pos]
      have hY0 : (0 : ℤ) ≤ (Y : ℤ) := by omega
      have hB0 : (0 : ℤ) ≤ (Bmax : ℤ) ^ 2 := sq_nonneg _
      constructor
      · dsimp only [Cbound]; nlinarith only [ha, hlow, hY0, hB0]
      · dsimp only [Cbound]; nlinarith only [ha, hhi, hY0, hB0]
    have hd_bound : -Dbound ≤ d ∧ d ≤ Dbound := by
      have h9ad : 9 * a * d = b * c - Q := by dsimp only [Q, hessQ]; ring
      have hP_leY : P ≤ (Y : ℤ) := by nlinarith only [hP_pos, hP2_le]
      have hQ_leY : |Q| ≤ (Y : ℤ) := hQP.trans hP_leY
      have hbc : |b * c| ≤ (Bmax : ℤ) * Cbound := by
        rw [abs_mul]; exact mul_le_mul hb_abs_int (abs_le.mpr hc_bound) (abs_nonneg c) (Nat.cast_nonneg Bmax)
      have h9abs : 9 * a * |d| ≤ (Bmax : ℤ) * Cbound + (Y : ℤ) := by
        have h1 : |9 * a * d| ≤ (Bmax : ℤ) * Cbound + (Y : ℤ) := by
          rw [h9ad]; linarith only [abs_sub (b * c) Q, hbc, hQ_leY]
        rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 9), abs_of_pos (by omega : 0 < a)] at h1
      have hd1 : |d| ≤ Dbound := by dsimp only [Dbound]; nlinarith only [ha, h9abs, abs_nonneg d]
      exact abs_le.mp hd1
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((a, b), (c, d)), ?_, rfl⟩, ha, hdpos, hdle, hQP, hPR⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_le⟩,
      Finset.mem_Icc.mpr hb_Icc⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc_bound, Finset.mem_Icc.mpr hd_bound⟩⟩
  let Tpos : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧
        cubicIrred f ∧ 0 < cubicDisc f ∧ cubicDisc f ≤ (Y : ℤ)}
  have hTsub : Tpos ⊆ cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ)) := by
    rintro O ⟨f, rfl, hirr, hdpos, hdle⟩
    obtain ⟨g, heq, ha, hgp, hgl, hQP, hPR⟩ := exists_reduced_pos Y f hirr hdpos hdle
    exact ⟨g, hred_mem g ha hgp hgl hQP hPR, (cubicOrbit_eq_of_equiv heq).symm⟩
  have hTfin : Tpos.Finite := (Red.finite_toSet.image _).subset hTsub
  refine ⟨hTfin, ?_⟩
  have hTcard_le : (Tpos.ncard : ℝ) ≤ (Red.card : ℝ) := by
    have h1 : Tpos.ncard ≤ (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard :=
      Set.ncard_le_ncard hTsub (Red.finite_toSet.image _)
    have h2 : (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard ≤ (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard :=
      Set.ncard_image_le Red.finite_toSet
    have h3 : (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard = Red.card := Set.ncard_coe_finset Red
    exact_mod_cast (h1.trans (h2.trans_eq h3))
  suffices hRed : (Red.card : ℝ) ≤ 3000 * YR from hTcard_le.trans hRed
  let ABC : Finset (ℕ × ℤ × ℤ) :=
    (Finset.Icc 1 Amax ×ˢ (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ) ×ˢ Finset.Icc (-Cbound) Cbound)).filter
      fun t => 1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
        ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ YR ^ (1 / 2 : ℝ)
  have hmaps_abc : ∀ f ∈ Red, (f.1.toNat, f.2.1, f.2.2.1) ∈ ABC := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hmem, ha, hdpos, hdle, hQP, hPR⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_map.mp hmem with ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, hbox, hEq⟩
    obtain ⟨habI, hcdI⟩ := Finset.mem_product.mp hbox
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
    obtain ⟨hcI, _⟩ := Finset.mem_product.mp hcdI
    change (a', b', c', d') = (a, b, c, d) at hEq
    simp only [Prod.mk.injEq] at hEq
    rw [hEq.1] at haI
    rw [hEq.2.1] at hbI
    rw [hEq.2.2.1] at hcI
    have haI' : 1 ≤ a ∧ a ≤ (Amax : ℤ) := Finset.mem_Icc.mp haI
    dsimp only at ha
    set P : ℤ := b ^ 2 - 3 * a * c
    change |hessQ (a, b, c, d)| ≤ P at hQP
    change P ≤ hessR (a, b, c, d) at hPR
    have h4PR : 4 * P * hessR (a, b, c, d) - hessQ (a, b, c, d) ^ 2 = 3 * cubicDisc (a, b, c, d) := hess_disc_identity (a, b, c, d)
    have hP_nn : 0 ≤ P := (abs_nonneg _).trans hQP
    have hQ2 : hessQ (a, b, c, d) ^ 2 ≤ P ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hP_nn] using hQP)
    have hP_pos : 1 ≤ P := by
      by_contra h0; have hP0 : P = 0 := by omega
      have hQ0 : hessQ (a, b, c, d) = 0 := abs_nonpos_iff.mp (by simpa [hP0] using hQP)
      rw [hP0, hQ0] at h4PR; omega
    have hP2_le : P ^ 2 ≤ (Y : ℤ) := by nlinarith
    have hP_sqrt : (P : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
      have h1 : (P : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hP2_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have ha_toNat : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha_nat_ge : 1 ≤ a.toNat := by omega
    have ha_nat_le : a.toNat ≤ Amax := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_nat_ge, ha_nat_le⟩,
      Finset.mem_product.mpr ⟨hbI, hcI⟩⟩, by dsimp only; rw [ha_toNat]; exact hP_pos,
      by dsimp only; rw [ha_toNat]; exact hP_sqrt⟩
  have hRed_eq : (Red.card : ℝ) = ∑ t ∈ ABC, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1, f.2.2.1)) hmaps_abc
  rw [hRed_eq]
  let ABC_ne : Finset (ℕ × ℤ × ℤ) := ABC.filter fun t => (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty
  have hdrop_empty : (∑ t ∈ ABC, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) =
      ∑ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ABC (fun t => (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty)]
    have hzero : (∑ t ∈ ABC.filter (fun t => ¬ (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty),
        ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp ht).2]
    linarith
  rw [hdrop_empty]
  have hfib_le : ∀ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) ≤
      2 + min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨htbox, hP1, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).1
    let Fib := Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = (a, b, c)
    let Sd : Finset ℤ := Fib.image fun f => f.2.2.2
    have hcard_eq : Fib.card = Sd.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro f1 hf1 f2 hf2 hd_eq
      have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
      have ha1_pos : 1 ≤ f1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2.1
      have ha2_pos : 1 ≤ f2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).2.1
      rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h1 h2 hd_eq
      have ha_eq : a1 = a2 := by omega
      rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, hbb, hcc⟩; rw [ha_eq, hbb, hcc, hd_eq]
    change (Fib.card : ℝ) ≤ _; rw [hcard_eq]
    refine card_d_pos_le Y hY a ha1 b c hP1 Sd fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
    obtain ⟨hfRed, hfEq⟩ := Finset.mem_filter.mp hf
    obtain ⟨_, ha1p, hdpos, hdle, hQP, _⟩ := Finset.mem_filter.mp hfRed
    simp only [Prod.mk.injEq] at hfEq
    have ha_eq : a1 = (a : ℤ) := by omega
    rcases hfEq with ⟨_, rfl, rfl⟩; subst ha_eq; exact ⟨hdpos, hdle, hQP⟩
  have hsum_le : (∑ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) ≤
      (∑ _t ∈ ABC_ne, (2 : ℝ)) +
      ∑ t ∈ ABC_ne, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hfib_le
  have hPartA : (∑ _t ∈ ABC_ne, (2 : ℝ)) ≤ 60 * YR := by
    have h1 : (∑ _t ∈ ABC_ne, (2 : ℝ)) ≤ 2 * (ABC.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (ABC_ne.card : ℝ) ≤ (ABC.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have h2 := pos_bound_PartA Y hY ABC fun t ht => by
      obtain ⟨htb, hP1, hPsq⟩ := Finset.mem_filter.mp ht
      have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
      exact ⟨haI.1, haI.2, by change t.2.1.natAbs ≤ Bmax; omega, hP1, hPsq⟩
    linarith
  let isCase1 : ℕ × ℤ × ℤ → Prop := fun t =>
    (t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
  have hsplit_min := (Finset.sum_filter_add_sum_filter_not ABC_ne isCase1
    (fun t => min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))))).symm
  have hPartB1 := pos_bound_PartB1 Y hY (ABC_ne.filter isCase1) fun t ht => by
    obtain ⟨htne, hc1⟩ := Finset.mem_filter.mp ht
    obtain ⟨htb, hP1, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp htne).1
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
    exact ⟨haI.1, haI.2, by change t.2.1.natAbs ≤ Bmax; omega, hP1, hc1⟩
  have hPartB2 := pos_bound_PartB2 Y hY (ABC_ne.filter fun t => ¬ isCase1 t) fun t ht => by
    obtain ⟨htne, hc2⟩ := Finset.mem_filter.mp ht
    obtain ⟨htA, hne⟩ := Finset.mem_filter.mp htne
    obtain ⟨htb, hP1, _⟩ := Finset.mem_filter.mp htA
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
    obtain ⟨⟨af, bf, cf, df⟩, hf⟩ := hne
    obtain ⟨hfRed, hft⟩ := Finset.mem_filter.mp hf
    obtain ⟨_, haf, hdpos, hdle, hQP, _⟩ := Finset.mem_filter.mp hfRed
    rcases t with ⟨a1, b1, c1⟩
    simp only [Prod.mk.injEq] at hft
    have haf_eq : af = (a1 : ℤ) := by omega
    rcases hft with ⟨_, rfl, rfl⟩; subst haf_eq
    dsimp only at hbI
    exact ⟨haI.1, haI.2, by change bf.natAbs ≤ Bmax; omega, hP1, hc2, df, hdpos, hdle, hQP⟩
  dsimp only [YR] at hsum_le hPartA hsplit_min ⊢
  linarith

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2.main_H2
