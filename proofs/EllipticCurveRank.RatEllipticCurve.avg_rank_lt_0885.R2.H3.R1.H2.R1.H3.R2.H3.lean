import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3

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

private lemma syzygy_identity_raw (a b c d : ℤ) :
    27 * a ^ 2 * cubicDisc (a, b, c, d) + (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) ^ 2 =
      4 * (b ^ 2 - 3 * a * c) ^ 3 := by
  simp only [cubicDisc]; ring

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
      have hp'0 : p' = 0 := congrArg Prod.fst h0
      have hr'0 : r' = 0 := congrArg Prod.snd h0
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
  set s₀ : ℤ := Int.gcdA p r
  set q₀ : ℤ := -(Int.gcdB p r)
  have hdet₀ : p * s₀ - q₀ * r = 1 := by dsimp only [s₀, q₀]; linarith
  set A₁ : ℝ := Q (p, r)
  set B₁ : ℝ := 2 * A * (p : ℝ) * (q₀ : ℝ) + B * ((p : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s₀ : ℝ)
  have hA₁_pos : 0 < A₁ := hQ_pos (p, r) hpr_ne
  set k : ℤ := round (-B₁ / (2 * A₁))
  set q : ℤ := q₀ + k * p
  set s : ℤ := s₀ + k * r
  have hdet : p * s - q * r = 1 := by dsimp only [q, s]; linarith
  refine ⟨p, q, r, s, hdet, ?_⟩
  dsimp only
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

private lemma disc_of_factor (a b c d θ B C : ℝ)
    (hb : b = B - a * θ) (hc : c = C - B * θ) (hd : d = -C * θ) :
    -(b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d) =
      (4 * a * C - B ^ 2) * (a * θ ^ 2 + B * θ + C) ^ 2 := by
  rw [hb, hc, hd]; ring

private lemma cubicDisc_cast (f : ℤ × ℤ × ℤ × ℤ) : (cubicDisc f : ℝ) =
    (f.2.1 : ℝ) ^ 2 * (f.2.2.1 : ℝ) ^ 2 - 4 * (f.1 : ℝ) * (f.2.2.1 : ℝ) ^ 3 -
    4 * (f.2.1 : ℝ) ^ 3 * (f.2.2.2 : ℝ) - 27 * (f.1 : ℝ) ^ 2 * (f.2.2.2 : ℝ) ^ 2 +
    18 * (f.1 : ℝ) * (f.2.1 : ℝ) * (f.2.2.1 : ℝ) * (f.2.2.2 : ℝ) := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicDisc]; push_cast; ring

private lemma exists_reduced_neg (Y : ℕ) (f : ℤ × ℤ × ℤ × ℤ)
    (hirr : cubicIrred f) (hge : -((Y : ℤ)) ≤ cubicDisc f) (hneg : cubicDisc f < 0) :
    ∃ (g : ℤ × ℤ × ℤ × ℤ) (θ B C : ℝ), cubicEquiv f g ∧ 1 ≤ g.1 ∧
      -((Y : ℤ)) ≤ cubicDisc g ∧ cubicDisc g < 0 ∧
      |B| ≤ (g.1 : ℝ) ∧ (g.1 : ℝ) ≤ C ∧
      (g.2.1 : ℝ) = B - (g.1 : ℝ) * θ ∧
      (g.2.2.1 : ℝ) = C - B * θ ∧
      (g.2.2.2 : ℝ) = -C * θ ∧
      -((cubicDisc g : ℝ)) = (4 * (g.1 : ℝ) * C - B ^ 2) * ((g.1 : ℝ) * θ ^ 2 + B * θ + C) ^ 2 := by
  have ha_ne : f.1 ≠ 0 := by
    have h := hirr 1 0 (Or.inl one_ne_zero); simpa [cubicEval] using h
  obtain ⟨f₀, heq₀, ha₀, hirr₀, hge₀, hneg₀⟩ :
      ∃ f₀ : ℤ × ℤ × ℤ × ℤ, cubicEquiv f f₀ ∧ 1 ≤ f₀.1 ∧ cubicIrred f₀ ∧
        -((Y : ℤ)) ≤ cubicDisc f₀ ∧ cubicDisc f₀ < 0 := by
    by_cases ha : 0 < f.1
    · exact ⟨f, cubicEquiv_equivalence.refl f, by omega, hirr, hge, hneg⟩
    · refine ⟨cubicAct (-1) 0 0 (-1) f, ⟨-1, 0, 0, -1, Or.inl (by ring), rfl⟩, ?_, ?_, ?_, ?_⟩
      · rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]; omega
      · intro x y hxy hev; rw [cubicEval_act] at hev
        exact hirr (-x) (-y) (by omega) (by simpa using hev)
      · rw [cubicDisc_act]; simpa using hge
      · rw [cubicDisc_act]; simpa using hneg
  rcases f₀ with ⟨a₀, b₀, c₀, d₀⟩
  let poly : ℝ → ℝ := fun t => (a₀ : ℝ) * t ^ 3 + (b₀ : ℝ) * t ^ 2 + (c₀ : ℝ) * t + (d₀ : ℝ)
  set M : ℝ := |(b₀ : ℝ)| + |(c₀ : ℝ)| + |(d₀ : ℝ)| + 2
  have hM2 : 2 ≤ M := by
    have h1 := abs_nonneg (b₀ : ℝ); have h2 := abs_nonneg (c₀ : ℝ); have h3 := abs_nonneg (d₀ : ℝ)
    dsimp only [M]; linarith
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
  have hM3_le : M ^ 3 ≤ (a₀ : ℝ) * M ^ 3 := le_mul_of_one_le_left (pow_nonneg (by linarith) 3) ha₀R
  have hdom : |(b₀ : ℝ)| * M ^ 2 + |(c₀ : ℝ)| * M + |(d₀ : ℝ)| ≤ M ^ 3 := by
    have hsub : M - |(b₀ : ℝ)| = |(c₀ : ℝ)| + |(d₀ : ℝ)| + 2 := by dsimp only [M]; ring
    have h1 : M ^ 3 - |(b₀ : ℝ)| * M ^ 2 = M ^ 2 * (|(c₀ : ℝ)| + |(d₀ : ℝ)| + 2) := by
      calc M ^ 3 - |(b₀ : ℝ)| * M ^ 2 = M ^ 2 * (M - |(b₀ : ℝ)|) := by ring
        _ = M ^ 2 * (|(c₀ : ℝ)| + |(d₀ : ℝ)| + 2) := by rw [hsub]
    have hMsq_ge_M : M ≤ M ^ 2 := by nlinarith
    have hMsq_ge_1 : 1 ≤ M ^ 2 := by nlinarith
    have hc_nn := abs_nonneg (c₀ : ℝ); have hd_nn := abs_nonneg (d₀ : ℝ)
    nlinarith
  have hpoly_pos : 0 ≤ poly M := by
    dsimp only [poly]
    have h1 := neg_abs_le (b₀ : ℝ); have h2 := neg_abs_le (c₀ : ℝ); have h3 := neg_abs_le (d₀ : ℝ)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have hpoly_neg : poly (-M) ≤ 0 := by
    dsimp only [poly]
    have h1 := le_abs_self (b₀ : ℝ); have h2 := neg_abs_le (c₀ : ℝ); have h3 := le_abs_self (d₀ : ℝ)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have hcont : ContinuousOn poly (Set.Icc (-M) M) := by dsimp only [poly]; fun_prop
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hpoly_neg, hpoly_pos⟩
  set A : ℝ := (a₀ : ℝ)
  set B : ℝ := (b₀ : ℝ) + A * θ
  set C : ℝ := (c₀ : ℝ) + B * θ
  have hb₀_eq : (b₀ : ℝ) = B - A * θ := by dsimp only [B]; ring
  have hc₀_eq : (c₀ : ℝ) = C - B * θ := by dsimp only [C]; ring
  have hd₀_eq : (d₀ : ℝ) = -C * θ := by dsimp only [poly, A, B, C] at hθ ⊢; linarith
  have hdisc₀_eq : (cubicDisc (a₀, b₀, c₀, d₀) : ℝ) =
      (B ^ 2 - 4 * A * C) * (A * θ ^ 2 + B * θ + C) ^ 2 := by
    simp only [cubicDisc]; push_cast
    change (b₀ : ℝ) ^ 2 * (c₀ : ℝ) ^ 2 - 4 * A * (c₀ : ℝ) ^ 3 - 4 * (b₀ : ℝ) ^ 3 * (d₀ : ℝ) -
      27 * A ^ 2 * (d₀ : ℝ) ^ 2 + 18 * A * (b₀ : ℝ) * (c₀ : ℝ) * (d₀ : ℝ) = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
  have hΔ : 0 < 4 * A * C - B ^ 2 := by
    have hd_neg : (cubicDisc (a₀, b₀, c₀, d₀) : ℝ) < 0 := by exact_mod_cast hneg₀
    rw [hdisc₀_eq] at hd_neg
    nlinarith [sq_nonneg (A * θ ^ 2 + B * θ + C)]
  obtain ⟨p₀, q₀, r₀, s₀, hdet₀, hA', hB', hC'⟩ := gauss_reduce_real_qf A B C (by linarith) hΔ
  have hpr_ne0 : (p₀ : ℝ) - θ * (r₀ : ℝ) ≠ 0 := by
    intro hzero
    have hpr_nz : p₀ ≠ 0 ∨ r₀ ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet₀; omega
    have hev_nz : (cubicEval (a₀, b₀, c₀, d₀) p₀ r₀ : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (hirr₀ p₀ r₀ hpr_nz)
    have hfac : (cubicEval (a₀, b₀, c₀, d₀) p₀ r₀ : ℝ) =
        ((p₀ : ℝ) - θ * (r₀ : ℝ)) * (A * (p₀ : ℝ) ^ 2 + B * (p₀ : ℝ) * (r₀ : ℝ) + C * (r₀ : ℝ) ^ 2) := by
      simp only [cubicEval]; push_cast
      change A * (p₀ : ℝ) ^ 3 + (b₀ : ℝ) * (p₀ : ℝ) ^ 2 * (r₀ : ℝ) + (c₀ : ℝ) * (p₀ : ℝ) * (r₀ : ℝ) ^ 2 +
        (d₀ : ℝ) * (r₀ : ℝ) ^ 3 = _
      rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
    rw [hfac, hzero, zero_mul] at hev_nz; exact hev_nz rfl
  obtain ⟨p, q, r, s, hdet, hlam, hA1, hB1, hC1⟩ :
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < (p : ℝ) - θ * (r : ℝ) ∧
        let A' := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
        let B' := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
          2 * C * (r : ℝ) * (s : ℝ)
        let C' := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
        0 < A' ∧ |B'| ≤ A' ∧ A' ≤ C' := by
    rcases lt_or_gt_of_ne hpr_ne0 with hlt | hgt
    · refine ⟨-p₀, -q₀, -r₀, -s₀, by linarith, by push_cast; linarith, ?_⟩
      dsimp only; push_cast
      have e1 : A * (-(p₀ : ℝ)) ^ 2 + B * -(p₀ : ℝ) * -(r₀ : ℝ) + C * (-(r₀ : ℝ)) ^ 2 =
          A * (p₀ : ℝ) ^ 2 + B * (p₀ : ℝ) * (r₀ : ℝ) + C * (r₀ : ℝ) ^ 2 := by ring
      have e2 : 2 * A * -(p₀ : ℝ) * -(q₀ : ℝ) + B * (-(p₀ : ℝ) * -(s₀ : ℝ) + -(q₀ : ℝ) * -(r₀ : ℝ)) +
          2 * C * -(r₀ : ℝ) * -(s₀ : ℝ) =
          2 * A * (p₀ : ℝ) * (q₀ : ℝ) + B * ((p₀ : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r₀ : ℝ)) +
          2 * C * (r₀ : ℝ) * (s₀ : ℝ) := by ring
      have e3 : A * (-(q₀ : ℝ)) ^ 2 + B * -(q₀ : ℝ) * -(s₀ : ℝ) + C * (-(s₀ : ℝ)) ^ 2 =
          A * (q₀ : ℝ) ^ 2 + B * (q₀ : ℝ) * (s₀ : ℝ) + C * (s₀ : ℝ) ^ 2 := by ring
      rw [e1, e2, e3]; exact ⟨hA', hB', hC'⟩
    · exact ⟨p₀, q₀, r₀, s₀, hdet₀, hgt, hA', hB', hC'⟩
  set lam : ℝ := (p : ℝ) - θ * (r : ℝ)
  set A' : ℝ := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
  set B' : ℝ := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s : ℝ)
  set C' : ℝ := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
  obtain ⟨g, hg_eq⟩ : ∃ g : ℤ × ℤ × ℤ × ℤ, g = cubicAct p q r s (a₀, b₀, c₀, d₀) := ⟨_, rfl⟩
  set θ₁ : ℝ := -((q : ℝ) - θ * (s : ℝ)) / lam
  set B₁ : ℝ := lam * B'
  set C₁ : ℝ := lam * C'
  have hg1 : (g.1 : ℝ) = lam * A' := by
    rw [hg_eq]; dsimp only [cubicAct, lam, A']; push_cast
    change A * (p : ℝ) ^ 3 + (b₀ : ℝ) * (p : ℝ) ^ 2 * (r : ℝ) + (c₀ : ℝ) * (p : ℝ) * (r : ℝ) ^ 2 +
      (d₀ : ℝ) * (r : ℝ) ^ 3 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
  have hg2 : (g.2.1 : ℝ) = B₁ - (g.1 : ℝ) * θ₁ := by
    rw [hg1, hg_eq]; dsimp only [cubicAct, B₁, θ₁, B', A', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change 3 * A * (p : ℝ) ^ 2 * (q : ℝ) + (b₀ : ℝ) * (2 * (p : ℝ) * (q : ℝ) * (r : ℝ) + (p : ℝ) ^ 2 * (s : ℝ)) +
      (c₀ : ℝ) * ((q : ℝ) * (r : ℝ) ^ 2 + 2 * (p : ℝ) * (r : ℝ) * (s : ℝ)) + 3 * (d₀ : ℝ) * (r : ℝ) ^ 2 * (s : ℝ) = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hg3 : (g.2.2.1 : ℝ) = C₁ - B₁ * θ₁ := by
    rw [hg_eq]; dsimp only [cubicAct, C₁, B₁, θ₁, C', B', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change 3 * A * (p : ℝ) * (q : ℝ) ^ 2 + (b₀ : ℝ) * ((q : ℝ) ^ 2 * (r : ℝ) + 2 * (p : ℝ) * (q : ℝ) * (s : ℝ)) +
      (c₀ : ℝ) * (2 * (q : ℝ) * (r : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) + 3 * (d₀ : ℝ) * (r : ℝ) * (s : ℝ) ^ 2 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hg4 : (g.2.2.2 : ℝ) = -C₁ * θ₁ := by
    rw [hg_eq]; dsimp only [cubicAct, C₁, θ₁, C', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change A * (q : ℝ) ^ 3 + (b₀ : ℝ) * (q : ℝ) ^ 2 * (s : ℝ) + (c₀ : ℝ) * (q : ℝ) * (s : ℝ) ^ 2 +
      (d₀ : ℝ) * (s : ℝ) ^ 3 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hdisc_g : cubicDisc g = cubicDisc (a₀, b₀, c₀, d₀) := by
    rw [hg_eq, cubicDisc_act, hdet]; ring
  have hdisc_fac : -((cubicDisc g : ℝ)) =
      (4 * (g.1 : ℝ) * C₁ - B₁ ^ 2) * ((g.1 : ℝ) * θ₁ ^ 2 + B₁ * θ₁ + C₁) ^ 2 := by
    rw [cubicDisc_cast g]
    exact disc_of_factor (g.1 : ℝ) (g.2.1 : ℝ) (g.2.2.1 : ℝ) (g.2.2.2 : ℝ) θ₁ B₁ C₁ hg2 hg3 hg4
  have hg1_pos : (0 : ℝ) < (g.1 : ℝ) := by rw [hg1]; exact mul_pos hlam hA1
  have hg1_int : 1 ≤ g.1 := by have : (0 : ℤ) < g.1 := Int.cast_pos (R := ℝ).mp hg1_pos; omega
  refine ⟨g, θ₁, B₁, C₁,
    cubicEquiv_equivalence.trans heq₀ ⟨p, q, r, s, Or.inl hdet, hg_eq.symm⟩,
    hg1_int, by rw [hdisc_g]; exact hge₀, by rw [hdisc_g]; exact hneg₀, ?_, ?_, hg2, hg3, hg4, hdisc_fac⟩
  · rw [hg1]; dsimp only [B₁]; rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left hB1 hlam.le
  · rw [hg1]; dsimp only [C₁]; exact mul_le_mul_of_nonneg_left hC1 hlam.le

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

private def isRedNeg (Y : ℕ) (g : ℤ × ℤ × ℤ × ℤ) : Prop :=
  1 ≤ g.1 ∧ -((Y : ℤ)) ≤ cubicDisc g ∧ cubicDisc g < 0 ∧
  ∃ θ B C : ℝ, |B| ≤ (g.1 : ℝ) ∧ (g.1 : ℝ) ≤ C ∧
    (g.2.1 : ℝ) = B - (g.1 : ℝ) * θ ∧
    (g.2.2.1 : ℝ) = C - B * θ ∧
    (g.2.2.2 : ℝ) = -C * θ ∧
    -((cubicDisc g : ℝ)) = (4 * (g.1 : ℝ) * C - B ^ 2) * ((g.1 : ℝ) * θ ^ 2 + B * θ + C) ^ 2

private lemma isRedNeg_d_bounds (a b c d : ℤ) (ha : 1 ≤ a) (θ B C : ℝ)
    (hBa : |B| ≤ (a : ℝ)) (haC : (a : ℝ) ≤ C)
    (hb_eq : (b : ℝ) = B - (a : ℝ) * θ) (hc_eq : (c : ℝ) = C - B * θ) (hd_eq : (d : ℝ) = -C * θ) :
    ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hB2 : B ^ 2 ≤ (a : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg B) hBa 2
  have hΔ : 0 < 4 * (a : ℝ) * C - B ^ 2 := by nlinarith
  have hq_pos : ∀ t : ℝ, 0 < (a : ℝ) * t ^ 2 + B * t + C := by
    intro t
    have h4 : 4 * (a : ℝ) * ((a : ℝ) * t ^ 2 + B * t + C) =
        (2 * (a : ℝ) * t + B) ^ 2 + (4 * (a : ℝ) * C - B ^ 2) := by ring
    have : 0 < 4 * (a : ℝ) * ((a : ℝ) * t ^ 2 + B * t + C) := by
      rw [h4]; nlinarith [sq_nonneg (2 * (a : ℝ) * t + B)]
    nlinarith
  have hfac : ∀ t : ℝ, (a : ℝ) * t ^ 3 + (b : ℝ) * t ^ 2 + (c : ℝ) * t + (d : ℝ) =
      (t - θ) * ((a : ℝ) * t ^ 2 + B * t + C) := by
    intro t; rw [hb_eq, hc_eq, hd_eq]; ring
  have hθ_lo : -((b : ℝ) / (a : ℝ)) - 1 ≤ θ := by
    have hB1 := (abs_le.mp hBa).1
    have hdiv : -(a : ℝ) - (b : ℝ) ≤ (a : ℝ) * θ := by linarith
    have := (div_le_iff₀' ha_pos).mpr hdiv
    have heq : (-(a : ℝ) - (b : ℝ)) / (a : ℝ) = -((b : ℝ) / (a : ℝ)) - 1 := by field_simp [ha_pos.ne']; ring
    linarith
  have hθ_hi : θ ≤ -((b : ℝ) / (a : ℝ)) + 1 := by
    have hB2' := (abs_le.mp hBa).2
    have hdiv : (a : ℝ) * θ ≤ (a : ℝ) - (b : ℝ) := by linarith
    have := (le_div_iff₀' ha_pos).mpr hdiv
    have heq : ((a : ℝ) - (b : ℝ)) / (a : ℝ) = -((b : ℝ) / (a : ℝ)) + 1 := by field_simp [ha_pos.ne']; ring
    linarith
  have hf_hi : 0 ≤ (a : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) + (d : ℝ) := by
    rw [hfac]; exact mul_nonneg (by linarith) (hq_pos _).le
  have hf_lo : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) + (d : ℝ) ≤ 0 := by
    rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq_pos _).le
  have hiden1 : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) =
      -(((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)) := by
    field_simp [ha_pos.ne']; ring
  have hiden2 : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) =
      -(((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)) := by
    field_simp [ha_pos.ne']; ring
  rw [hiden1] at hf_hi; rw [hiden2] at hf_lo
  constructor <;> linarith

private lemma isRedNeg_bounds (Y : ℕ) (hY : 1 ≤ Y) (a b c d : ℤ)
    (h : isRedNeg Y (a, b, c, d)) :
    (a : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) ∧
    |(b : ℝ)| ≤ 2 * (Y : ℝ) ^ (1 / 4 : ℝ) ∧
    (∃ C : ℝ, (a : ℝ) ≤ C ∧ C ≤ ((Y : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) ∧
      (2 * (a : ℝ) ≤ |(b : ℝ)| → C ≤ 16 * (a : ℝ) * (Y : ℝ) / (b : ℝ) ^ 4) ∧
      -|(b : ℝ)| ≤ (c : ℝ) ∧ (c : ℝ) ≤ C + |(b : ℝ)| + (a : ℝ)) ∧
    ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ) := by
  rcases h with ⟨ha, hge, hneg, θ, B, C, hBa, haC, hb_eq, hc_eq, hd_eq, hdisc_eq⟩
  dsimp only at ha hBa haC hb_eq hc_eq hd_eq hdisc_eq
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hC_pos : 0 < C := lt_of_lt_of_le ha_pos haC
  have hB2 : B ^ 2 ≤ (a : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg B) hBa 2
  have h3aC : 3 * (a : ℝ) * C ≤ 4 * (a : ℝ) * C - B ^ 2 := by nlinarith
  set W : ℝ := (a : ℝ) * θ ^ 2 + B * θ + C
  have hW_C : (3 / 4 : ℝ) * C ≤ W := by
    have hsq : 0 ≤ (a : ℝ) * (θ + B / (2 * (a : ℝ))) ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
    have hid : W = (a : ℝ) * (θ + B / (2 * (a : ℝ))) ^ 2 + (C - B ^ 2 / (4 * (a : ℝ))) := by
      dsimp only [W]; field_simp [ha_pos.ne']; ring
    have hB4 : B ^ 2 / (4 * (a : ℝ)) ≤ (a : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hW_θ : (3 / 4 : ℝ) * (a : ℝ) * θ ^ 2 ≤ W := by
    have hsq : 0 ≤ ((a : ℝ) / 4) * (θ + 2 * B / (a : ℝ)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hid : W = (3 / 4 : ℝ) * (a : ℝ) * θ ^ 2 + ((a : ℝ) / 4) * (θ + 2 * B / (a : ℝ)) ^ 2 +
        (C - B ^ 2 / (a : ℝ)) := by
      dsimp only [W]; field_simp [ha_pos.ne']; ring
    have hBa' : B ^ 2 / (a : ℝ) ≤ (a : ℝ) := (div_le_iff₀ ha_pos).mpr (by nlinarith)
    linarith
  have hD_le : -((cubicDisc (a, b, c, d) : ℝ)) ≤ (Y : ℝ) := by
    have hR : -((Y : ℝ)) ≤ (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hge
    linarith
  have hprod : (3 * (a : ℝ) * C) * W ^ 2 ≤ (Y : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h3aC (sq_nonneg W)
    linarith
  have haC3 : (a : ℝ) * C ^ 3 ≤ (Y : ℝ) := by
    have hW2 : ((3 / 4 : ℝ) * C) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW_C 2
    have h1 : (3 * (a : ℝ) * C) * ((3 / 4 : ℝ) * C) ^ 2 ≤ (Y : ℝ) := by nlinarith
    nlinarith [pow_pos hC_pos 3]
  have ha4 : (a : ℝ) ^ 4 ≤ (Y : ℝ) := by
    have : (a : ℝ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ ha_pos.le haC 3; nlinarith
  have ha_le : (a : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) ha4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h; norm_num at h; exact h
  have hC_le : C ≤ ((Y : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) := by
    have hC3 : C ^ 3 ≤ (Y : ℝ) / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
    have h := Real.rpow_le_rpow (by positivity) hC3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le] at h; norm_num at h; exact h
  have ha3Cθ4 : (a : ℝ) ^ 3 * C * θ ^ 4 ≤ (Y : ℝ) := by
    have hW2 : ((3 / 4 : ℝ) * (a : ℝ) * θ ^ 2) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW_θ 2
    have h1 : (3 * (a : ℝ) * C) * ((3 / 4 : ℝ) * (a : ℝ) * θ ^ 2) ^ 2 ≤ (Y : ℝ) := by nlinarith
    have hpos : 0 ≤ (a : ℝ) ^ 3 * C * θ ^ 4 := by positivity
    nlinarith
  have haθ_le : (a : ℝ) * |θ| ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((a : ℝ) * |θ|) ^ 4 ≤ (Y : ℝ) := by
      have hsq : ((a : ℝ) * |θ|) ^ 4 = (a : ℝ) ^ 4 * θ ^ 4 := by
        rw [mul_pow, show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [hsq]
      have h2 : (a : ℝ) ^ 4 ≤ (a : ℝ) ^ 3 * C := by
        have := mul_le_mul_of_nonneg_left haC (pow_nonneg ha_pos.le 3); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (sq_nonneg θ) 2)
      have h4 : (a : ℝ) ^ 4 * (θ ^ 2) ^ 2 = (a : ℝ) ^ 4 * θ ^ 4 := by ring
      have h5 : (a : ℝ) ^ 3 * C * (θ ^ 2) ^ 2 = (a : ℝ) ^ 3 * C * θ ^ 4 := by ring
      linarith
    have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
  have hb_le : |(b : ℝ)| ≤ 2 * (Y : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hb_eq]; have h1 := abs_sub B ((a : ℝ) * θ); rw [abs_mul, abs_of_pos ha_pos] at h1; linarith
  have hC_b4 : 2 * (a : ℝ) ≤ |(b : ℝ)| → C ≤ 16 * (a : ℝ) * (Y : ℝ) / (b : ℝ) ^ 4 := by
    intro hb2a
    have haθ_ge : |(b : ℝ)| / 2 ≤ (a : ℝ) * |θ| := by
      have h1 : |(b : ℝ)| ≤ |B| + (a : ℝ) * |θ| := by
        rw [hb_eq]; have := abs_sub B ((a : ℝ) * θ); rwa [abs_mul, abs_of_pos ha_pos] at this
      linarith
    have hpow4 := pow_le_pow_left₀ (by positivity) haθ_ge 4
    have hrew1 : (|(b : ℝ)| / 2) ^ 4 = (b : ℝ) ^ 4 / 16 := by
      rw [div_pow, show |(b : ℝ)| ^ 4 = (|(b : ℝ)| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hrew2 : ((a : ℝ) * |θ|) ^ 4 = (a : ℝ) ^ 4 * θ ^ 4 := by
      rw [mul_pow, show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [hrew1, hrew2] at hpow4
    have hmul := mul_le_mul_of_nonneg_left hpow4 hC_pos.le
    have hCa4 : C * ((a : ℝ) ^ 4 * θ ^ 4) ≤ (a : ℝ) * (Y : ℝ) := by
      have : C * ((a : ℝ) ^ 4 * θ ^ 4) = (a : ℝ) * ((a : ℝ) ^ 3 * C * θ ^ 4) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left ha3Cθ4 ha_pos.le
    have hb_ne : (b : ℝ) ≠ 0 := abs_pos.mp (by linarith)
    have hb4_pos : 0 < (b : ℝ) ^ 4 := pow_pos (sq_pos_of_ne_zero hb_ne) 2 |> fun h => by linarith
    rw [le_div_iff₀ hb4_pos]; linarith
  have hc_lo_hi : -|(b : ℝ)| ≤ (c : ℝ) ∧ (c : ℝ) ≤ C + |(b : ℝ)| + (a : ℝ) := by
    have hBθ : |B * θ| ≤ |(b : ℝ)| + (a : ℝ) := by
      have h1 : (a : ℝ) * |θ| ≤ |(b : ℝ)| + (a : ℝ) := by
        have : (a : ℝ) * θ = B - (b : ℝ) := by linarith [hb_eq]
        have h2 := abs_sub B (b : ℝ); rw [← this, abs_mul, abs_of_pos ha_pos] at h2; linarith
      rw [abs_mul]; have h2 := mul_le_mul_of_nonneg_right hBa (abs_nonneg θ); linarith
    obtain ⟨h1, h2⟩ := abs_le.mp hBθ
    exact ⟨by linarith [hc_eq, haC], by linarith [hc_eq]⟩
  have hd_b := isRedNeg_d_bounds a b c d ha θ B C hBa haC hb_eq hc_eq hd_eq
  exact ⟨ha_le, hb_le, ⟨C, haC, hC_le, hC_b4, hc_lo_hi.1, hc_lo_hi.2⟩, hd_b.1, hd_b.2⟩

private lemma card_d_neg_bound1 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (S : Finset ℤ) (hS : ∀ d ∈ S, isRedNeg Y (a, b, c, d)) :
    (S.card : ℝ) ≤ 2 + 2 * ((b : ℝ) ^ 2 / (a : ℝ) + max 0 (c : ℝ) + (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set L : ℝ := ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)
  set U : ℝ := ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)
  by_cases hne : S.Nonempty
  · obtain ⟨d0, hd0⟩ := hne
    have hLU : L ≤ U := by
      have hb := isRedNeg_bounds Y hY a b c d0 (hS d0 hd0)
      push_cast at hb; linarith [hb.2.2.2.1, hb.2.2.2.2]
    have h1 := card_int_in_interval_le L U hLU S fun d hd => by
      have hb := isRedNeg_bounds Y hY a b c d (hS d hd)
      push_cast at hb; exact ⟨hb.2.2.2.1, hb.2.2.2.2⟩
    have hdiff : U - L = 2 * ((b : ℝ) ^ 2 / (a : ℝ) + (c : ℝ) + (a : ℝ)) := by
      dsimp only [L, U]; field_simp [ha_pos.ne']; ring
    linarith [le_max_right 0 (c : ℝ)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma card_d_neg_bound2 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (hP : 0 < ((b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)))
    (S : Finset ℤ) (hS : ∀ d ∈ S, -((Y : ℤ)) ≤ cubicDisc (a, b, c, d) ∧ cubicDisc (a, b, c, d) < 0) :
    (S.card : ℝ) ≤ 2 + (Y : ℝ) / (2 * ((b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)) ^ (3 / 2 : ℝ)) := by
  classical
  set P : ℝ := (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let u : ℤ → ℝ := fun d =>
    (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) + (27 * (a : ℝ) ^ 2) * (d : ℝ)
  let Spos := S.filter fun d => 0 ≤ u d
  let Sneg := S.filter fun d => ¬ 0 ≤ u d
  have hcard_split : (S.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    exact_mod_cast (card_filter_add_not S (fun d => 0 ≤ u d)).symm
  set L : ℝ := 2 * P ^ (3 / 2 : ℝ)
  set U : ℝ := Real.sqrt (4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ))
  have hL_sq : L ^ 2 = 4 * P ^ 3 := by
    dsimp only [L]; rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP.le]; norm_num
  have hL_pos : 0 < L := mul_pos two_pos (Real.rpow_pos_of_pos hP _)
  have hU_sq : U ^ 2 = 4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ) := Real.sq_sqrt (by positivity)
  have hL_le_U : L ≤ U := by
    have h1 : L ^ 2 ≤ 4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by
      rw [hL_sq]; linarith [show 0 ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) by positivity]
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hL_pos.le] at h2
  have hdiff : U - L ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) / (4 * P ^ (3 / 2 : ℝ)) := by
    have hprod : (U - L) * (U + L) = 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by linarith [hU_sq, hL_sq]
    have hUL : 4 * P ^ (3 / 2 : ℝ) ≤ U + L := by dsimp only [L]; linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith [hL_le_U]
  have hu_bounds : ∀ d ∈ S, L ≤ |u d| ∧ |u d| ≤ U := by
    intro d hd
    obtain ⟨hdge, hdneg⟩ := hS d hd
    have hsyz := syzygy_identity_raw a b c d
    have huR : 27 * (a : ℝ) ^ 2 * (cubicDisc (a, b, c, d) : ℝ) + (u d) ^ 2 = 4 * P ^ 3 := by
      have h1 : ((27 * (a : ℤ) ^ 2 * cubicDisc (a, b, c, d) +
          (2 * b ^ 3 - 9 * (a : ℤ) * b * c + 27 * (a : ℤ) ^ 2 * d) ^ 2 : ℤ) : ℝ) =
          ((4 * (b ^ 2 - 3 * (a : ℤ) * c) ^ 3 : ℤ) : ℝ) := by exact_mod_cast hsyz
      push_cast at h1; dsimp only [u, P]; linarith
    have hD_neg : (cubicDisc (a, b, c, d) : ℝ) < 0 := by exact_mod_cast hdneg
    have hD_ge : -((Y : ℝ)) ≤ (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hdge
    have hu_sq_ge : L ^ 2 ≤ |u d| ^ 2 := by rw [sq_abs, hL_sq]; nlinarith [sq_nonneg (a : ℝ)]
    have hu_sq_le : |u d| ^ 2 ≤ U ^ 2 := by rw [sq_abs, hU_sq]; nlinarith [sq_nonneg (a : ℝ)]
    constructor
    · nlinarith [abs_nonneg (u d), hL_pos]
    · nlinarith [abs_nonneg (u d), Real.sqrt_nonneg (4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ))]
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
  have hdiv_le : 2 * ((U - L) / (27 * (a : ℝ) ^ 2)) ≤ (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 27 * (a : ℝ) ^ 2)
    have ha2_ne : (27 * (a : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
    have hP32_ne : P ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
    have h2 : 2 * ((27 * (a : ℝ) ^ 2 * (Y : ℝ) / (4 * P ^ (3 / 2 : ℝ))) / (27 * (a : ℝ) ^ 2)) =
        (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by field_simp [ha2_ne, hP32_ne]; ring
    linarith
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

private lemma fold_b_sum (M Bmax : ℕ) (Ssub : Finset ℤ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hSsub : ∀ b ∈ Ssub, M ≤ b.natAbs ∧ b.natAbs ≤ Bmax) :
    (∑ b ∈ Ssub, g b.natAbs) ≤ 2 * ∑ k ∈ Finset.Icc M Bmax, g k := by
  classical
  have hmaps_k : ∀ b ∈ Ssub, b.natAbs ∈ Finset.Icc M Bmax := fun b hb => Finset.mem_Icc.mpr (hSsub b hb)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) hmaps_k, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hconst : (∑ b ∈ Ssub.filter (fun b => b.natAbs = k), g b.natAbs) =
      ((Ssub.filter (fun b => b.natAbs = k)).card : ℝ) * g k := by
    calc (∑ b ∈ Ssub.filter (fun b => b.natAbs = k), g b.natAbs)
        = ∑ _b ∈ Ssub.filter (fun b => b.natAbs = k), g k :=
          Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hg k)
  have hsub2 : Ssub.filter (fun b => b.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := by
    intro b hb
    have hk : b.natAbs = k := (Finset.mem_filter.mp hb).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.natAbs_eq b with hpos | hneg
    · left; omega
    · right; omega
  have hcard2 : (Ssub.filter (fun b => b.natAbs = k)).card ≤ 2 :=
    (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
  exact_mod_cast hcard2

private lemma neg_bound_R1 (Y : ℕ) (hY : 1 ≤ Y) (R1 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR1 : ∀ f ∈ R1, isRedNeg Y f ∧ f.2.1.natAbs ≤ 12 * f.1.toNat) :
    (R1.card : ℝ) ≤ 250000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) + (Amax : ℤ) + 2
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let T1 : Finset (ℕ × ℤ × ℤ) :=
    (Finset.Icc 1 Amax ×ˢ (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ) ×ˢ Finset.Icc (-Cbound) Cbound)).filter
      fun t => t.2.1.natAbs ≤ 12 * t.1 ∧ -(12 * (t.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧
        (t.2.2 : ℝ) ≤ (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ) + 13 * (t.1 : ℝ)
  have hmaps1 : ∀ f ∈ R1, (f.1.toNat, f.2.1, f.2.2.1) ∈ T1 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12⟩ := hR1 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    obtain ⟨ha_le, hb_le, ⟨C, _, hC_le, _, hc_lo, hc_hi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_eq : (a.toNat : ℝ) = (a : ℝ) := toNat_cast_real (by omega)
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [ha_eq]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hC_leY : C ≤ YR := by
      have h1 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le (show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha)) (by norm_num)
      exact hC_le.trans (h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR)))
    have hb_abs : |(b : ℝ)| ≤ 12 * (a.toNat : ℝ) := by
      rw [← natAbs_cast_real]; exact_mod_cast hb12
    have hb_absB : |(b : ℝ)| ≤ (Bmax : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb_nat
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    have haR : (a : ℝ) ≤ (Amax : ℝ) := by rw [← ha_eq]; exact_mod_cast ha_nat
    have hc_int : -Cbound ≤ c ∧ c ≤ Cbound := by
      constructor
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb_leB, Finset.mem_Icc.mpr hc_int⟩⟩,
      hb12, by dsimp only; linarith, by dsimp only; rw [ha_eq]; linarith⟩
  have hR1_eq : (R1.card : ℝ) = ∑ t ∈ T1, ((R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1, f.2.2.1)) hmaps1
  rw [hR1_eq]
  have hpt1 : ∀ t ∈ T1, ((R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) ≤
      320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ) := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨htbox, hb12, hclo, hchi⟩ := Finset.mem_filter.mp ht
    dsimp only at hb12 hclo hchi ⊢
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have ha_le_Y3 : (a : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 : (a : ℝ) ^ 4 ≤ YR := by
        have := pow_le_pow_left₀ ha_pos.le ha_le 4
        rw [← Real.rpow_natCast (YR ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have h2 : (a : ℝ) ^ 3 ≤ YR / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h3; norm_num at h3; exact h3
    let Fib := R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = (a, b, c)
    let Sd := Fib.image fun f => f.2.2.2
    have hceq : Fib.card = Sd.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro f1 hf1 f2 hf2 hd
      have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
      have ha1p : 1 ≤ f1.1 := (hR1 f1 (Finset.mem_filter.mp hf1).1).1.1
      have ha2p : 1 ≤ f2.1 := (hR1 f2 (Finset.mem_filter.mp hf2).1).1.1
      rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h1 h2 hd
      have hae : a1 = a2 := by omega
      rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, hb2, hc2⟩; rw [hae, hb2, hc2, hd]
    change (Fib.card : ℝ) ≤ _
    rw [hceq]
    have hbd := card_d_neg_bound1 Y hY a ha1 b c Sd fun d hd => by
      rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
      obtain ⟨hfR1, hEq⟩ := Finset.mem_filter.mp hf
      have hred := (hR1 (a1, b1, c1, d1) hfR1).1
      have ha1p : 1 ≤ a1 := hred.1
      simp only [Prod.mk.injEq] at hEq
      have hae : a1 = (a : ℤ) := by omega
      rcases hEq with ⟨_, rfl, rfl⟩; subst hae; exact hred
    have hb2_le : (b : ℝ) ^ 2 / (a : ℝ) ≤ 144 * (a : ℝ) := by
      have hbR : |(b : ℝ)| ≤ 12 * (a : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb12
      have hb2 : (b : ℝ) ^ 2 ≤ 144 * (a : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (b : ℝ)]
      exact (div_le_iff₀ ha_pos).mpr (by linarith)
    have hc_max : max 0 (c : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) + 13 * (a : ℝ) := max_le (by positivity) hchi
    linarith
  have hmaps_a : ∀ t ∈ T1, t.1 ∈ Finset.Icc 1 Amax := fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  refine (Finset.sum_le_sum hpt1).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => t.1) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ)) ≤ 216000 * YR ^ (3 / 4 : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have ha_le_Y3 : (a : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 : (a : ℝ) ^ 4 ≤ YR := by
        have := pow_le_pow_left₀ ha_pos.le ha_le 4
        rw [← Real.rpow_natCast (YR ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have h2 : (a : ℝ) ^ 3 ≤ YR / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h3; norm_num at h3; exact h3
    have hconst : (∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ)) =
        ((T1.filter (fun t => t.1 = a)).card : ℝ) * (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by
      calc (∑ t ∈ T1.filter (fun t => t.1 = a), _)
          = ∑ _t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) :=
            Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    set Lc : ℝ := -(12 * (a : ℝ))
    set Uc : ℝ := (YR / (a : ℝ)) ^ (1 / 3 : ℝ) + 13 * (a : ℝ)
    have hcard_bc : ((T1.filter (fun t => t.1 = a)).card : ℝ) ≤
        (25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by
      let Sbc := (T1.filter fun t => t.1 = a).image fun t => (t.2.1, t.2.2)
      have hceq : (T1.filter fun t => t.1 = a).card = Sbc.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro t1 ht1 t2 ht2 hEq
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq] at h1 h2 hEq; rw [h1, h2, hEq.1, hEq.2]
      rw [hceq]
      have hsub : Sbc ⊆ Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ)) ×ˢ Finset.Icc ⌈Lc⌉ ⌊Uc⌋ := by
        intro bc hbc
        rcases Finset.mem_image.mp hbc with ⟨⟨a1, b1, c1⟩, ht, hEq⟩
        obtain ⟨ht1, haeq⟩ := Finset.mem_filter.mp ht
        dsimp only at haeq; subst haeq
        obtain ⟨_, hb12, hclo, hchi⟩ := Finset.mem_filter.mp ht1
        dsimp only at hb12 hclo hchi
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hclo, Int.le_floor.mpr hchi⟩⟩
      have hcard1 : (Sbc.card : ℝ) ≤
          ((Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card : ℝ) *
          ((Finset.Icc ⌈Lc⌉ ⌊Uc⌋).card : ℝ) := by
        have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
      have hB_c : ((Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card : ℝ) ≤ 25 * (a : ℝ) := by
        have hnat : (Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card = 24 * a + 1 := by
          simp only [Int.card_Icc]; omega
        rw [hnat]; push_cast; linarith
      have hC_c : ((Finset.Icc ⌈Lc⌉ ⌊Uc⌋).card : ℝ) ≤ 27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1 := card_int_in_interval_le Lc Uc (by dsimp only [Lc, Uc]; linarith)
          (Finset.Icc ⌈Lc⌉ ⌊Uc⌋) fun x hx => by
            have := Finset.mem_Icc.mp hx
            exact ⟨(Int.le_ceil Lc).trans (by exact_mod_cast this.1),
              (by exact_mod_cast this.2 : (x : ℝ) ≤ (⌊Uc⌋ : ℝ)).trans (Int.floor_le Uc)⟩
        dsimp only [Lc, Uc] at h1; linarith
      exact hcard1.trans (mul_le_mul hB_c hC_c (Nat.cast_nonneg _) (by positivity))
    have hmul : ((25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) *
        (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) ≤ 216000 * YR ^ (3 / 4 : ℝ) := by
      have h23 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) =
          YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add (by positivity), show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
          Real.div_rpow hY_pos.le ha_pos.le, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
      have ha13 : (a : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) = (a : ℝ) ^ (1 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have ha13_le : (a : ℝ) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 12 : ℝ) := by
        have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have hY34 : YR ^ (2 / 3 : ℝ) * YR ^ (1 / 12 : ℝ) = YR ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc ((25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) * (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))
          = 216000 * ((a : ℝ) * ((YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) := by ring
        _ = 216000 * (YR ^ (2 / 3 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)))) := by rw [h23]; ring
        _ = 216000 * (YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (1 / 3 : ℝ)) := by rw [ha13]
        _ ≤ 216000 * (YR ^ (2 / 3 : ℝ) * YR ^ (1 / 12 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha13_le (by positivity)) (by norm_num)
        _ = 216000 * YR ^ (3 / 4 : ℝ) := by rw [hY34]
    exact (mul_le_mul_of_nonneg_right hcard_bc (by positivity)).trans hmul
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ))
      ≤ ∑ _a ∈ Finset.Icc 1 Amax, 216000 * YR ^ (3 / 4 : ℝ) := Finset.sum_le_sum hfib_a
    _ = ((Finset.Icc 1 Amax).card : ℝ) * (216000 * YR ^ (3 / 4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ YR ^ (1 / 4 : ℝ) * (216000 * YR ^ (3 / 4 : ℝ)) := by
        rw [Nat.card_Icc]; have : Amax + 1 - 1 = Amax := by omega
        rw [this]; exact mul_le_mul_of_nonneg_right hAfl (by positivity)
    _ = 216000 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
    _ = 216000 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    _ ≤ 250000 * YR := by linarith

private lemma neg_bound_R2_inner (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) :
    let YR : ℝ := (Y : ℝ)
    let Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
    (∑ k ∈ Finset.Icc 1 Bmax,
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))) ≤
      40 * YR ^ (3 / 4 : ℝ) + 132 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        72 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
  classical
  dsimp only
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set YR : ℝ := (Y : ℝ)
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hBfl : (Bmax : ℝ) ≤ 2 * YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  set T6 : ℝ := ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
  set T5 : ℝ := ((a : ℝ) * YR) ^ (1 / 5 : ℝ)
  have hT6_pos : 0 < T6 := Real.rpow_pos_of_pos (by positivity) _
  have hT5_pos : 0 < T5 := Real.rpow_pos_of_pos (by positivity) _
  let g : ℕ → ℝ := fun k =>
    let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
  have hpt_g : ∀ k ∈ Finset.Icc 1 Bmax, g k ≤
      (8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) +
      (if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) +
      (if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) +
      (if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) +
      (if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hne_k : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hne_a : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hk_neg2 : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
    have hk_neg7 : (k : ℝ) ^ (-7 : ℝ) = ((k : ℝ) ^ 7)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
    dsimp only [g]
    set Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    set m := min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)
    have h1 : (4 * (k : ℝ) + Chi) * 2 ≤ 8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have : Chi ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := min_le_left _ _; linarith
    have h2 : (4 * (k : ℝ)) * m ≤
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      split_ifs
      · have := mul_le_mul_of_nonneg_left (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
          (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have hrew : 4 * (k : ℝ) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) = 16 * (k : ℝ) ^ 3 / (a : ℝ) := by ring
        linarith
      · have := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
          (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have hrew : 4 * (k : ℝ) * (2 * YR / (k : ℝ) ^ 3) = 8 * YR * (k : ℝ) ^ (-2 : ℝ) := by
          rw [hk_neg2]; field_simp [hne_k]; ring
        linarith
    have h3 : Chi * m ≤
        (if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) +
        (if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) +
        (if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) := by
      have hm_nn : 0 ≤ m := le_min (by positivity) (by positivity)
      by_cases h6 : (k : ℝ) ≤ T6
      · rw [if_pos h6, if_neg (not_not.mpr h6)]
        have ha1' := mul_le_mul (min_le_left ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
          (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
        have hrew : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) =
            4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) := by ring
        have hnn3 : 0 ≤ if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [if_neg h6, if_pos h6]
        by_cases h5 : (k : ℝ) ≤ T5
        · rw [if_neg (not_not.mpr h5)]
          have ha2' := mul_le_mul (min_le_right ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
            (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
          have hrew : (16 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) =
              64 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k, hne_a]; ring
          linarith
        · rw [if_pos h5]
          have ha3' := mul_le_mul (min_le_right ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
            (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
          have hrew : (16 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (2 * YR / (k : ℝ) ^ 3) =
              32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by rw [hk_neg7]; field_simp [hne_k]; ring
          have hnn2 : 0 ≤ 64 * YR * (k : ℝ) ^ (-2 : ℝ) := by positivity
          linarith
    have hexp : (4 * (k : ℝ) + Chi) * (2 + m) = (4 * (k : ℝ) + Chi) * 2 + (4 * (k : ℝ)) * m + Chi * m := by ring
    linarith
  have hI0 : (∑ k ∈ Finset.Icc 1 Bmax, (8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) ≤ 40 * YR ^ (3 / 4 : ℝ) := by
    have hpt : ∀ k ∈ Finset.Icc 1 Bmax, 8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ 18 * YR ^ (1 / 2 : ℝ) := by
      intro k hk
      have hk_le : (k : ℝ) ≤ 2 * YR ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (Bmax : ℝ)).trans hBfl
      have h1 : YR ^ (1 / 4 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have h2 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        exact (Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le ha1R) (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
          (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      linarith
    calc (∑ k ∈ Finset.Icc 1 Bmax, _)
        ≤ ∑ _k ∈ Finset.Icc 1 Bmax, 18 * YR ^ (1 / 2 : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc 1 Bmax).card : ℝ) * (18 * YR ^ (1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * YR ^ (1 / 4 : ℝ)) * (18 * YR ^ (1 / 2 : ℝ)) := by
          rw [Nat.card_Icc]; have : Bmax + 1 - 1 = Bmax := by omega
          rw [this]; exact mul_le_mul_of_nonneg_right hBfl (by positivity)
      _ = 36 * (YR ^ (1 / 4 : ℝ) * YR ^ (1 / 2 : ℝ)) := by ring
      _ = 36 * YR ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      _ ≤ 40 * YR ^ (3 / 4 : ℝ) := by linarith [Real.rpow_nonneg hY_pos.le (3 / 4 : ℝ)]
  have hI1 : (∑ k ∈ Finset.Icc 1 Bmax,
      if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
      32 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Bmax) (fun k : ℕ => (k : ℝ) ≤ T5)]
    set K5 : ℕ := Nat.floor T5
    have hleft : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5),
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
        16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hpt : ∀ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5),
          (if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
          16 * T5 ^ 3 / (a : ℝ) := by
        intro k hk; have hle := (Finset.mem_filter.mp hk).2; rw [if_pos hle]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hle 3) (by norm_num)) ha_pos.le
      have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5) ⊆ Finset.Icc 1 K5 := fun k hk =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Nat.le_floor (Finset.mem_filter.mp hk).2⟩
      have hcard : (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5)).card : ℝ) ≤ T5 := by
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
        have h2 : K5 + 1 - 1 = K5 := by omega
        rw [h2] at h1
        exact (by exact_mod_cast h1 : _ ≤ (K5 : ℝ)).trans (Nat.floor_le hT5_pos.le)
      have hT54 : T5 * (16 * T5 ^ 3 / (a : ℝ)) = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h1 : T5 ^ 4 = (a : ℝ) ^ (4 / 5 : ℝ) * YR ^ (4 / 5 : ℝ) := by
          dsimp only [T5]
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
            show (1 / 5 : ℝ) * (4 : ℕ) = 4 / 5 by norm_num, Real.mul_rpow ha_pos.le hY_pos.le]
        have h2 : (a : ℝ) ^ (4 / 5 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ), ← Real.rpow_add ha_pos]; congr 1; norm_num
        calc T5 * (16 * T5 ^ 3 / (a : ℝ)) = 16 * (T5 ^ 4 / (a : ℝ)) := by ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * ((a : ℝ) ^ (4 / 5 : ℝ) / (a : ℝ)) := by rw [h1]; ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [h2]
      calc (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5), _)
          ≤ ∑ _k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5), (16 * T5 ^ 3 / (a : ℝ)) := Finset.sum_le_sum hpt
        _ = (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5)).card : ℝ) * (16 * T5 ^ 3 / (a : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T5 * (16 * T5 ^ 3 / (a : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hT54
    have hright : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)),
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
        16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      set M5 : ℕ := max 1 (Nat.ceil T5)
      have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)) ⊆ Finset.Icc M5 Bmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
      have heq : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)),
          if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) =
          8 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-2 : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_filter.mp hk).2]
      rw [heq]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 := sum_rpow_neg_tail_le 2 (by norm_num) M5 Bmax (le_max_left _ _)
      have hM5_ge : T5 ≤ (M5 : ℝ) := (Nat.le_ceil T5).trans (by exact_mod_cast le_max_right 1 _)
      have hM5_inv : (M5 : ℝ) ^ (1 - 2 : ℝ) ≤ T5 ^ (-1 : ℝ) := by
        norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hT5_pos hM5_ge
      have hcomb : 8 * YR * (2 * T5 ^ (-1 : ℝ)) = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        dsimp only [T5]
        rw [← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * -1 = -(1 / 5 : ℝ) by norm_num,
          Real.mul_rpow ha_pos.le hY_pos.le]
        have hY45 : YR * YR ^ (-(1 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
          nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 8 * YR * (2 * ((a : ℝ) ^ (-(1 / 5 : ℝ)) * YR ^ (-(1 / 5 : ℝ))))
            = 16 * (YR * YR ^ (-(1 / 5 : ℝ))) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45]
      have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
      rw [h21] at h2
      calc 8 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-2 : ℝ)
          ≤ 8 * YR * ∑ k ∈ Finset.Icc M5 Bmax, (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 8 * YR * (2 * (M5 : ℝ) ^ (1 - 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 8 * YR * (2 * T5 ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM5_inv (by norm_num)) (by positivity)
        _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
    linarith
  have hI2 : (∑ k ∈ Finset.Icc 1 Bmax,
      if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) ≤
      4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Finset.sum_filter]; set K6 : ℕ := Nat.floor T6
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6) ⊆ Finset.Icc 1 K6 := fun k hk =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Nat.le_floor (Finset.mem_filter.mp hk).2⟩
    have hcard : (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6)).card : ℝ) ≤ T6 := by
      have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
      have h2 : K6 + 1 - 1 = K6 := by omega
      rw [h2] at h1
      exact (by exact_mod_cast h1 : _ ≤ (K6 : ℝ)).trans (Nat.floor_le hT6_pos.le)
    have hpt : ∀ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6),
        4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) ≤
        4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ) := fun k hk =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Finset.mem_filter.mp hk).2 2) (by positivity)) ha_pos.le
    have hT63 : T6 * (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) =
        4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h1 : T6 ^ 3 = (a : ℝ) * YR ^ (1 / 2 : ℝ) := by
        dsimp only [T6]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, Real.mul_rpow (by positivity) hY_pos.le,
          ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]; norm_num
      rw [Real.div_rpow hY_pos.le ha_pos.le]
      have hY56 : YR ^ (1 / 3 : ℝ) * YR ^ (1 / 2 : ℝ) = YR ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      calc T6 * (4 * (YR ^ (1 / 3 : ℝ) / (a : ℝ) ^ (1 / 3 : ℝ)) * T6 ^ 2 / (a : ℝ))
          = 4 * (YR ^ (1 / 3 : ℝ) / (a : ℝ) ^ (1 / 3 : ℝ)) * (T6 ^ 3 / (a : ℝ)) := by ring
        _ = 4 * (YR ^ (1 / 3 : ℝ) * YR ^ (1 / 2 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [h1]; field_simp [ha_ne]
        _ = 4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56, ← Real.rpow_neg ha_pos.le]
    calc (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6), _)
        ≤ ∑ _k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6),
            (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6)).card : ℝ) *
            (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T6 * (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hT63
  have hI3 : (∑ k ∈ Finset.Icc 1 Bmax,
      if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) ≤
      128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]; set M6 : ℕ := max 1 (Nat.ceil T6)
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T6)) ⊆ Finset.Icc M6 Bmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 := sum_rpow_neg_tail_le 2 (by norm_num) M6 Bmax (le_max_left _ _)
    have hM6_ge : T6 ≤ (M6 : ℝ) := (Nat.le_ceil T6).trans (by exact_mod_cast le_max_right 1 _)
    have hM6_inv : (M6 : ℝ) ^ (1 - 2 : ℝ) ≤ T6 ^ (-1 : ℝ) := by
      norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hT6_pos hM6_ge
    have hcomb : 64 * YR * (2 * T6 ^ (-1 : ℝ)) = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [T6]
      rw [← Real.rpow_mul (by positivity), show (1 / 6 : ℝ) * -1 = -(1 / 6 : ℝ) by norm_num,
        Real.mul_rpow (by positivity) hY_pos.le, ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]
      have h26 : ((2 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -(1 / 3 : ℝ) := by norm_num
      have hY56 : YR * YR ^ (-(1 / 6 : ℝ)) = YR ^ (5 / 6 : ℝ) := by
        nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      rw [h26]
      calc 64 * YR * (2 * ((a : ℝ) ^ (-(1 / 3 : ℝ)) * YR ^ (-(1 / 6 : ℝ))))
          = 128 * (YR * YR ^ (-(1 / 6 : ℝ))) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
        _ = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56]
    have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
    rw [h21] at h2
    calc 64 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T6)), (k : ℝ) ^ (-2 : ℝ)
        ≤ 64 * YR * ∑ k ∈ Finset.Icc M6 Bmax, (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 64 * YR * (2 * (M6 : ℝ) ^ (1 - 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 64 * YR * (2 * T6 ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM6_inv (by norm_num)) (by positivity)
      _ = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hcomb
  have hI4 : (∑ k ∈ Finset.Icc 1 Bmax,
      if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) ≤
      40 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]; set M5 : ℕ := max 1 (Nat.ceil T5)
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)) ⊆ Finset.Icc M5 Bmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-7 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 := sum_rpow_neg_tail_le 7 (by norm_num) M5 Bmax (le_max_left _ _)
    have hM5_ge : T5 ≤ (M5 : ℝ) := (Nat.le_ceil T5).trans (by exact_mod_cast le_max_right 1 _)
    have hM5_pow : (M5 : ℝ) ^ (1 - 7 : ℝ) ≤ T5 ^ (-6 : ℝ) := by
      have h17 : (1 : ℝ) - 7 = -6 := by norm_num
      rw [h17]
      exact Real.rpow_le_rpow_of_nonpos hT5_pos hM5_ge (by norm_num)
    have hcomb : 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * T5 ^ (-6 : ℝ)) =
        (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      dsimp only [T5]
      rw [← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * -6 = -(6 / 5 : ℝ) by norm_num,
        Real.mul_rpow ha_pos.le hY_pos.le]
      have ha15 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have hY45 : YR ^ 2 * YR ^ (-(6 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast YR 2, ← Real.rpow_add hY_pos]; congr 1; norm_num
      calc 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) ^ (-(6 / 5 : ℝ)) * YR ^ (-(6 / 5 : ℝ))))
          = (32 * (7 / (7 - 1 : ℝ))) * (YR ^ 2 * YR ^ (-(6 / 5 : ℝ))) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45, ha15]; norm_num
    have hnn : 0 ≤ YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    calc 32 * (a : ℝ) * YR ^ 2 * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-7 : ℝ)
        ≤ 32 * (a : ℝ) * YR ^ 2 * ∑ k ∈ Finset.Icc M5 Bmax, (k : ℝ) ^ (-7 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * (M5 : ℝ) ^ (1 - 7 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * T5 ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM5_pow (by norm_num)) (by positivity)
      _ = (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
      _ ≤ 40 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by linarith
  have hsum_k := Finset.sum_le_sum hpt_g
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_k
  linarith

private lemma neg_bound_R2 (Y : ℕ) (hY : 1 ≤ Y) (R2 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR2 : ∀ f ∈ R2, isRedNeg Y f ∧ ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat) ∧
      (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ))) :
    (R2.card : ℝ) ≤ 20000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB2 := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter fun ab => ¬ (ab.2.natAbs ≤ 12 * ab.1)
  have hmaps2 : ∀ f ∈ R2, (f.1.toNat, f.2.1) ∈ AB2 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12, _⟩ := hR2 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    obtain ⟨ha_le, hb_le, _, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_Icc.mpr hb_leB⟩, hb12⟩
  have hR2_eq : (R2.card : ℝ) = ∑ ab ∈ AB2, ((R2.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1)) hmaps2
  rw [hR2_eq]
  have hfib2 : ∀ ab ∈ AB2, ((R2.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) ≤
      let a := ab.1; let k := ab.2.natAbs
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have hb12 : 12 * a < b.natAbs := lt_of_not_ge (Finset.mem_filter.mp hab).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    set k : ℕ := b.natAbs
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk12 : 12 * (a : ℝ) < (k : ℝ) := by exact_mod_cast hb12
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hb_abs : |(b : ℝ)| = (k : ℝ) := (natAbs_cast_real b).symm
    set Chi : ℝ := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    let F := R2.filter fun f => (f.1.toNat, f.2.1) = (a, b)
    let Sc := F.image fun f => f.2.2.1
    have hF_eq : (F.card : ℝ) = ∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1)
        (fun f hf => Finset.mem_image_of_mem (fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1) hf)
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    have hSc_card : (Sc.card : ℝ) ≤ 4 * (k : ℝ) + Chi := by
      have hlin := card_int_in_interval_le (-(k : ℝ)) (Chi + (k : ℝ) + (a : ℝ))
        (by have : 0 ≤ Chi := le_min (by positivity) (by positivity); linarith) Sc fun c hc => by
          rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
          obtain ⟨hfR2, hEq⟩ := Finset.mem_filter.mp hf
          have hred := (hR2 (a1, b1, c1, d1) hfR2).1
          have ha1p : 1 ≤ a1 := hred.1
          simp only [Prod.mk.injEq] at hEq
          have hae : a1 = (a : ℤ) := by omega
          have hbe : b1 = b := hEq.2
          subst a1; subst b1
          obtain ⟨_, _, ⟨C, _, hC1, hC2, hclo, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c1 d1 hred
          push_cast at hC1 hC2 hclo hchi
          have hC_Chi : C ≤ Chi := by
            refine le_min hC1 ?_
            have h2a : 2 * (a : ℝ) ≤ |(b : ℝ)| := by rw [hb_abs]; linarith
            have hb4 : (b : ℝ) ^ 4 = (k : ℝ) ^ 4 := by
              rw [show (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 by ring, ← sq_abs (b : ℝ), hb_abs]; ring
            simpa [hb4] using hC2 h2a
          rw [hb_abs] at hclo hchi; exact ⟨hclo, by linarith⟩
      linarith
    have hpt_c : ∀ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) ≤
        2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a0, b0, c0, d0⟩, hf0, rfl⟩
      obtain ⟨hf0R2, hEq0⟩ := Finset.mem_filter.mp hf0
      obtain ⟨hred0, _, hc_le_b2⟩ := hR2 (a0, b0, c0, d0) hf0R2
      have ha0p : 1 ≤ a0 := hred0.1
      simp only [Prod.mk.injEq] at hEq0
      have ha0e : a0 = (a : ℤ) := by omega
      have hb0e : b0 = b := hEq0.2
      subst a0; subst b0
      have hb2_eq : (b : ℝ) ^ 2 = (k : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
      have hc_le : (c0 : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := by push_cast at hc_le_b2; rwa [hb2_eq] at hc_le_b2
      let Sd := (F.filter fun f => f.2.2.1 = c0).image fun f => f.2.2.2
      have hceq : (F.filter fun f => f.2.2.1 = c0).card = Sd.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro f1 hf1 f2 hf2 hd
        obtain ⟨hf1F, hc1⟩ := Finset.mem_filter.mp hf1; obtain ⟨hf2F, hc2⟩ := Finset.mem_filter.mp hf2
        have h1 := (Finset.mem_filter.mp hf1F).2; have h2 := (Finset.mem_filter.mp hf2F).2
        have ha1' : 1 ≤ f1.1 := (hR2 f1 (Finset.mem_filter.mp hf1F).1).1.1
        have ha2' : 1 ≤ f2.1 := (hR2 f2 (Finset.mem_filter.mp hf2F).1).1.1
        rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h1 h2 hc1 hc2 hd
        have hae : a1 = a2 := by omega
        rw [hae, h1.2, h2.2, hc1, hc2, hd]
      rw [hceq]
      have hSd_red : ∀ d ∈ Sd, isRedNeg Y (a, b, c0, d) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hmem, rfl⟩
        obtain ⟨hfF, hc1⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hfR2, hab1⟩ := Finset.mem_filter.mp hfF
        have hred := (hR2 (a1, b1, c1, d1) hfR2).1
        have ha1p : 1 ≤ a1 := hred.1
        simp only [Prod.mk.injEq] at hab1 hc1
        have hae : a1 = (a : ℤ) := by omega
        have hbe : b1 = b := hab1.2
        subst a1; subst b1; subst c1; exact hred
      have hb1 : (Sd.card : ℝ) ≤ 2 + 4 * (k : ℝ) ^ 2 / (a : ℝ) := by
        have h := card_d_neg_bound1 Y hY a ha1 b c0 Sd hSd_red; rw [hb2_eq] at h
        have hmax : max 0 (c0 : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := max_le (by positivity) hc_le
        have ha_le_k2 : (a : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have : (k : ℝ) ^ 2 / (6 * (a : ℝ)) = (1 / 6 : ℝ) * ((k : ℝ) ^ 2 / (a : ℝ)) := by ring
        have : 4 * (k : ℝ) ^ 2 / (a : ℝ) = 4 * ((k : ℝ) ^ 2 / (a : ℝ)) := by ring
        linarith
      have hb2 : (Sd.card : ℝ) ≤ 2 + 2 * YR / (k : ℝ) ^ 3 := by
        have hP_ge : (k : ℝ) ^ 2 / 2 ≤ (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c0 : ℝ) := by
          rw [hb2_eq]
          have := mul_le_mul_of_nonneg_left hc_le (by positivity : (0 : ℝ) ≤ 3 * (a : ℝ))
          have hrew : 3 * (a : ℝ) * ((k : ℝ) ^ 2 / (6 * (a : ℝ))) = (k : ℝ) ^ 2 / 2 := by field_simp [ha_pos.ne']; ring
          linarith
        have hP_pos : 0 < (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c0 : ℝ) := lt_of_lt_of_le (by positivity) hP_ge
        have h := card_d_neg_bound2 Y hY a ha1 b c0 hP_pos Sd fun d hd => by
          have hr := hSd_red d hd; exact ⟨hr.2.1, hr.2.2.1⟩
        have hrpow := Real.rpow_le_rpow (by positivity) hP_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h2le4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        have h2_32' : (k : ℝ) ^ 3 / 2 ≤ 2 * ((k : ℝ) ^ 2 / 2) ^ (3 / 2 : ℝ) := by
          have h1 : ((k : ℝ) ^ 2 / 2) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (k : ℝ) 2,
              ← Real.rpow_mul hk_pos.le]; norm_num
          rw [h1]
          have := div_le_div_of_nonneg_left (pow_nonneg hk_pos.le 3) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ)) h2le4
          linarith
        have hdiv' := div_le_div_of_nonneg_left hY_pos.le (by positivity : (0 : ℝ) < (k : ℝ) ^ 3 / 2)
          (h2_32'.trans (mul_le_mul_of_nonneg_left hrpow (by norm_num)))
        have hrew' : YR / ((k : ℝ) ^ 3 / 2) = 2 * YR / (k : ℝ) ^ 3 := by ring
        linarith
      exact (le_min hb1 hb2).trans_eq (by rw [min_add_add_left])
    calc (∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ))
        ≤ ∑ _c ∈ Sc, (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := Finset.sum_le_sum hpt_c
      _ = (Sc.card : ℝ) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hSc_card (by positivity)
  refine (Finset.sum_le_sum hfib2).trans ?_
  have hmaps_a : ∀ ab ∈ AB2, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB2.filter (fun ab => ab.1 = a),
        let a' := ab.1; let k := ab.2.natAbs
        let Chi := min ((YR / (a' : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a' : ℝ) * YR / (k : ℝ) ^ 4)
        (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a' : ℝ)) (2 * YR / (k : ℝ) ^ 3))) ≤
      100 * YR ^ (3 / 4 : ℝ) + 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    let Fa := AB2.filter fun ab => ab.1 = a
    let Sb := Fa.image Prod.snd
    have hinj_b : Set.InjOn Prod.snd (Fa : Set (ℕ × ℤ)) := by
      intro x hx y hy hEq
      exact Prod.ext (Eq.trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2.symm) hEq
    have heq_Sb : (∑ ab ∈ Fa,
        let a' := ab.1; let k := ab.2.natAbs
        let Chi := min ((YR / (a' : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a' : ℝ) * YR / (k : ℝ) ^ 4)
        (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a' : ℝ)) (2 * YR / (k : ℝ) ^ 3))) =
        ∑ b ∈ Sb,
          let k := b.natAbs
          let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
          (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by
      rw [Finset.sum_image hinj_b]
      exact Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
    rw [heq_Sb]
    have hSb_bounds : ∀ b ∈ Sb, 1 ≤ b.natAbs ∧ b.natAbs ≤ Bmax := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
      obtain ⟨hAB2, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
      obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hAB2
      have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
      dsimp only at hgt; omega
    let g : ℕ → ℝ := fun k =>
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
    have hfold := fold_b_sum 1 Bmax Sb g (fun _ => by dsimp only [g]; positivity) hSb_bounds
    have hinner := neg_bound_R2_inner Y hY a ha1
    have hnn1 : 0 ≤ YR ^ (3 / 4 : ℝ) := by positivity
    have hnn2 : 0 ≤ YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hnn3 : 0 ≤ YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    linarith
  have hS0 : (∑ _a ∈ Finset.Icc 1 Amax, 100 * YR ^ (3 / 4 : ℝ)) ≤ 100 * YR := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hAeq : Amax + 1 - 1 = Amax := by omega
    rw [hAeq]
    have h1 := mul_le_mul_of_nonneg_right hAfl (by positivity : (0 : ℝ) ≤ 100 * YR ^ (3 / 4 : ℝ))
    have h2 : YR ^ (1 / 4 : ℝ) * (100 * YR ^ (3 / 4 : ℝ)) = 100 * YR := by
      calc YR ^ (1 / 4 : ℝ) * (100 * YR ^ (3 / 4 : ℝ)) = 100 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
        _ = 100 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    linarith
  have hS1 : (∑ a ∈ Finset.Icc 1 Amax, 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 700 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 400 * YR ^ (5 / 6 : ℝ))
    have h2 : 400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) = 600 * YR := by
      have hY1 : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
          = (400 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
        _ = 600 * YR := by rw [hY1]; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 400 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 300 * YR ^ (4 / 5 : ℝ))
    have h2 : 300 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = 375 * YR := by
      have hY1 : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 300 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (300 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = 375 * YR := by rw [hY1]; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB2.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (100 * YR ^ (3 / 4 : ℝ) +
          400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
          300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_le_sum hfib_a
    _ = (∑ _a ∈ Finset.Icc 1 Amax, 100 * YR ^ (3 / 4 : ℝ)) +
        (∑ a ∈ Finset.Icc 1 Amax, 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 20000 * YR := by linarith

private lemma neg_bound_R3 (Y : ℕ) (hY : 1 ≤ Y) (R3 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR3 : ∀ f ∈ R3, isRedNeg Y f ∧ ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat) ∧
      ¬ ((f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))) :
    (R3.card : ℝ) ≤ 20000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB3 := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => ¬ (ab.2.natAbs ≤ 12 * ab.1) ∧ (ab.2.natAbs : ℝ) ≤ 3 * ((ab.1 : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
  have hmaps3 : ∀ f ∈ R3, (f.1.toNat, f.2.1) ∈ AB3 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12, hc_gt⟩ := hR3 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_eq : (a.toNat : ℝ) = (a : ℝ) := toNat_cast_real (by omega)
    obtain ⟨ha_le, hb_le, ⟨C, _, _, hC2, _, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [ha_eq]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hk12 : 12 * (a : ℝ) < (b.natAbs : ℝ) := by rw [← ha_eq]; exact_mod_cast lt_of_not_ge hb12
    have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := (natAbs_cast_real b).symm
    have hb2_eq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
    have hC_b4 : C ≤ 16 * (a : ℝ) * YR / (b.natAbs : ℝ) ^ 4 := by
      have h2a : 2 * (a : ℝ) ≤ |(b : ℝ)| := by rw [hb_abs]; linarith
      have hb4 : (b : ℝ) ^ 4 = (b.natAbs : ℝ) ^ 4 := by
        rw [show (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 by ring, hb2_eq]; ring
      simpa [hb4] using hC2 h2a
    have hc_gt' : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) < (c : ℝ) := by
      rw [← hb2_eq]; exact lt_of_not_ge hc_gt
    have hk6 : (b.natAbs : ℝ) ^ 6 ≤ 729 * (a : ℝ) ^ 2 * YR := by
      have hka : (b.natAbs : ℝ) + (a : ℝ) ≤ (b.natAbs : ℝ) ^ 2 / (8 * (a : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hC_gt : (b.natAbs : ℝ) ^ 2 / (24 * (a : ℝ)) < C := by
        rw [hb_abs] at hchi
        have : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) - (b.natAbs : ℝ) ^ 2 / (8 * (a : ℝ)) =
            (b.natAbs : ℝ) ^ 2 / (24 * (a : ℝ)) := by field_simp [ha_pos.ne']; ring
        linarith
      have hmul := hC_gt.le.trans hC_b4
      have hk4_pos : 0 < (b.natAbs : ℝ) ^ 4 := pow_pos (by linarith) 4
      have h1 : (b.natAbs : ℝ) ^ 6 ≤ 384 * (a : ℝ) ^ 2 * YR := by
        have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 24 * (a : ℝ)) hk4_pos).mp hmul; nlinarith
      nlinarith [sq_nonneg (a : ℝ)]
    have hk_le : (b.natAbs : ℝ) ≤ 3 * ((a.toNat : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
      rw [ha_eq]
      have h1 := Real.rpow_le_rpow (by positivity) hk6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (b.natAbs : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      have h2 : (729 * (a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) = 3 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
        rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        have h729 : (729 : ℝ) ^ (1 / 6 : ℝ) = 3 := by
          rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num,
            ← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h729]
      linarith
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_Icc.mpr hb_leB⟩, hb12, hk_le⟩
  have hR3_eq : (R3.card : ℝ) = ∑ ab ∈ AB3, ((R3.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1)) hmaps3
  rw [hR3_eq]
  have hfib3 : ∀ ab ∈ AB3, ((R3.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) ≤
      200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have hk12 : 12 * (a : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast lt_of_not_ge (Finset.mem_filter.mp hab).2.1
    have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := (natAbs_cast_real b).symm
    have hb2_eq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
    let F := R3.filter fun f => (f.1.toNat, f.2.1) = (a, b)
    let Sc := F.image fun f => f.2.2.1
    have hF_eq : (F.card : ℝ) = ∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1)
        (fun f hf => Finset.mem_image_of_mem (fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1) hf)
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    have hc_bound : ∀ c ∈ Sc, 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
      obtain ⟨hfR3, hEq⟩ := Finset.mem_filter.mp hf
      obtain ⟨hred, _, hc_gt⟩ := hR3 (a1, b1, c1, d1) hfR3
      have ha1p : 1 ≤ a1 := hred.1
      simp only [Prod.mk.injEq] at hEq
      have hae : a1 = (a : ℤ) := by omega
      have hbe : b1 = b := hEq.2
      subst a1; subst b1
      obtain ⟨_, _, ⟨C, _, hC1, _, _, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c1 d1 hred
      push_cast at hC1 hchi
      have hc_gt' : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) < (c1 : ℝ) := by
        push_cast at hc_gt; rw [← hb2_eq]; exact lt_of_not_ge hc_gt
      have h1 : (b.natAbs : ℝ) + (a : ℝ) ≤ (13 / 24 : ℝ) * ((b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))) := by
        rw [show (13 / 24 : ℝ) * ((b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))) = 13 * (b.natAbs : ℝ) ^ 2 / (144 * (a : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      rw [hb_abs] at hchi
      exact ⟨(by positivity : (0 : ℝ) ≤ (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))).trans hc_gt'.le,
        by linarith [Real.rpow_nonneg (div_nonneg hY_pos.le ha_pos.le) (1 / 3 : ℝ)]⟩
    have hSc_card : (Sc.card : ℝ) ≤ 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 := card_int_in_interval_le 0 (3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (by positivity) Sc hc_bound
      have hY3_ge1 : (1 : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1' : (a : ℝ) ≤ YR := ha_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR))
        exact Real.one_le_rpow ((one_le_div ha_pos).mpr h1') (by norm_num)
      linarith
    have hpt_c : ∀ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) ≤ 50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a0, b0, c0, d0⟩, hf0, rfl⟩
      obtain ⟨hf0R3, hEq0⟩ := Finset.mem_filter.mp hf0
      obtain ⟨hred0, _, hc_gt⟩ := hR3 (a0, b0, c0, d0) hf0R3
      have ha0p : 1 ≤ a0 := hred0.1
      simp only [Prod.mk.injEq] at hEq0
      have ha0e : a0 = (a : ℤ) := by omega
      have hb0e : b0 = b := hEq0.2
      subst a0; subst b0
      have hc_gt' : (b : ℝ) ^ 2 / (6 * (a : ℝ)) < (c0 : ℝ) := by push_cast at hc_gt; exact lt_of_not_ge hc_gt
      have hc_le : (c0 : ℝ) ≤ 3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := (hc_bound c0 hc).2
      let Sd := (F.filter fun f => f.2.2.1 = c0).image fun f => f.2.2.2
      have hceq : (F.filter fun f => f.2.2.1 = c0).card = Sd.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro f1 hf1 f2 hf2 hd
        obtain ⟨hf1F, hc1⟩ := Finset.mem_filter.mp hf1; obtain ⟨hf2F, hc2⟩ := Finset.mem_filter.mp hf2
        have h1 := (Finset.mem_filter.mp hf1F).2; have h2 := (Finset.mem_filter.mp hf2F).2
        have ha1' : 1 ≤ f1.1 := (hR3 f1 (Finset.mem_filter.mp hf1F).1).1.1
        have ha2' : 1 ≤ f2.1 := (hR3 f2 (Finset.mem_filter.mp hf2F).1).1.1
        rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h1 h2 hc1 hc2 hd
        have hae : a1 = a2 := by omega
        rw [hae, h1.2, h2.2, hc1, hc2, hd]
      rw [hceq]
      have hbd := card_d_neg_bound1 Y hY a ha1 b c0 Sd fun d hd => by
        rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hmem, rfl⟩
        obtain ⟨hfF, hc1⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hfR3, hab1⟩ := Finset.mem_filter.mp hfF
        have hred := (hR3 (a1, b1, c1, d1) hfR3).1
        have ha1p : 1 ≤ a1 := hred.1
        simp only [Prod.mk.injEq] at hab1 hc1
        have hae : a1 = (a : ℤ) := by omega
        have hbe : b1 = b := hab1.2
        subst a1; subst b1; subst c1; exact hred
      have hb2a : (b : ℝ) ^ 2 / (a : ℝ) ≤ 6 * (c0 : ℝ) := by
        have : (b : ℝ) ^ 2 / (a : ℝ) = 6 * ((b : ℝ) ^ 2 / (6 * (a : ℝ))) := by field_simp [ha_pos.ne']
        linarith
      have ha_le_c : (a : ℝ) ≤ (c0 : ℝ) := by
        have h1 : (a : ℝ) ≤ (b : ℝ) ^ 2 / (6 * (a : ℝ)) := by rw [hb2_eq, le_div_iff₀ (by positivity)]; nlinarith
        linarith
      have hmax : max 0 (c0 : ℝ) = (c0 : ℝ) := max_eq_right (hc_bound c0 hc).1
      have hY3_ge1 : (1 : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1' : (a : ℝ) ≤ YR := ha_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR))
        exact Real.one_le_rpow ((one_le_div ha_pos).mpr h1') (by norm_num)
      rw [hmax] at hbd; linarith
    have h23 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) = (YR / (a : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc (∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ))
        ≤ ∑ _c ∈ Sc, (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := Finset.sum_le_sum hpt_c
      _ = (Sc.card : ℝ) * (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) * (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hSc_card (by positivity)
      _ = 200 * ((YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by ring
      _ = 200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ) := by rw [h23]
  refine (Finset.sum_le_sum hfib3).trans ?_
  have hmaps_a : ∀ ab ∈ AB3, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ)) ≤
      1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hconst : (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ)) =
        ((AB3.filter (fun ab => ab.1 = a)).card : ℝ) * (200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ)) := by
      calc (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), _)
          = ∑ _ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ) :=
            Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    set L : ℝ := 3 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
    have hcard_b : ((AB3.filter (fun ab => ab.1 = a)).card : ℝ) ≤ 7 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
      let Sb := (AB3.filter fun ab => ab.1 = a).image Prod.snd
      have hceq : (AB3.filter fun ab => ab.1 = a).card = Sb.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro x hx y hy hEq; exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hEq
      rw [hceq]
      have h1 := card_int_in_interval_le (-L) L (neg_le_self (by positivity : (0 : ℝ) ≤ L)) Sb fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
        obtain ⟨hAB3, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
        have hle := (Finset.mem_filter.mp hAB3).2.2
        have habs : |(b1 : ℝ)| ≤ L := by rw [← natAbs_cast_real]; exact hle
        exact abs_le.mp habs
      have hge1 : 1 ≤ ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have h1Y : (1 : ℝ) ≤ (a : ℝ) ^ 2 * YR := by nlinarith
        exact Real.one_le_rpow h1Y (by norm_num)
      dsimp only [L] at h1; linarith
    have hcomb : (7 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)) * (200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ)) =
        1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hY_pos.le, ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le,
        Real.div_rpow hY_pos.le ha_pos.le, div_eq_mul_inv (YR ^ (2 / 3 : ℝ)), ← Real.rpow_neg ha_pos.le]
      have h26 : ((2 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 / 3 := by norm_num
      have hY56 : YR ^ (1 / 6 : ℝ) * YR ^ (2 / 3 : ℝ) = YR ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      have ha3 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) = (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      rw [h26]
      calc (7 * ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ))) * (200 * (YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ))))
          = 1400 * (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 3 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
        _ = 1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56, ha3]
    exact (mul_le_mul_of_nonneg_right hcard_b (by positivity)).trans_eq hcomb
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 Amax, 1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := Finset.sum_le_sum hfib_a
    _ = 1400 * YR ^ (5 / 6 : ℝ) * ∑ a ∈ Finset.Icc 1 Amax, (a : ℝ) ^ (-(1 / 3 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 1400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num)) (by positivity)
    _ = 2100 * YR := by
        have hY1 : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
        calc 1400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
            = (1400 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
          _ = 2100 * YR := by rw [hY1]; norm_num
    _ ≤ 20000 * YR := by linarith

theorem main_H3 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H3 := by
  classical
  refine ⟨300000, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) + (Amax : ℤ) + 2
  set Dbound : ℤ := ((Bmax : ℤ) + (Amax : ℤ) + 1) * (Cbound + (Bmax : ℤ) + (Amax : ℤ) + 1) + 2
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (Amax : ℤ) ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)) ×ˢ
      (Finset.Icc (-Cbound) Cbound ×ˢ Finset.Icc (-Dbound) Dbound)).map
      ⟨fun x => (x.1.1, x.1.2, x.2.1, x.2.2), fun x y h => by
        rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  let Red : Finset (ℤ × ℤ × ℤ × ℤ) := box.filter (isRedNeg Y)
  have hred_mem : ∀ g : ℤ × ℤ × ℤ × ℤ, isRedNeg Y g → g ∈ Red := by
    rintro ⟨a, b, c, d⟩ hg
    have ha : 1 ≤ a := hg.1
    obtain ⟨ha_le, hb_le, ⟨C, haC, hC_le, _, hc_lo, hc_hi⟩, hd_lo, hd_hi⟩ := isRedNeg_bounds Y hY a b c d hg
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have ha_leA : a ≤ (Amax : ℤ) := by omega
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) := by omega
    have hC_leY : C ≤ YR := by
      have h1 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le (show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha)) (by norm_num)
      exact hC_le.trans (h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR)))
    have hbR : |(b : ℝ)| ≤ (Bmax : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb_nat
    have haR : (a : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast ha_leA
    have hc_int : -Cbound ≤ c ∧ c ≤ Cbound := by
      constructor
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
    have hd_int : -Dbound ≤ d ∧ d ≤ Dbound := by
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hcR : |(c : ℝ)| ≤ (Cbound : ℝ) := abs_le.mpr ⟨by exact_mod_cast hc_int.1, by exact_mod_cast hc_int.2⟩
      have hU_abs : |((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)| ≤ (Dbound : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))]
        have h1 : |(b : ℝ) + (a : ℝ)| ≤ (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le (b : ℝ) (a : ℝ); rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at this; linarith
        have h2 : |(c : ℝ) + (b : ℝ) + (a : ℝ)| ≤ (Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le ((c : ℝ) + (b : ℝ)) (a : ℝ); have := abs_add_le (c : ℝ) (b : ℝ)
          rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at *; linarith
        have hdiv : |(b : ℝ) + (a : ℝ)| * |(c : ℝ) + (b : ℝ) + (a : ℝ)| / (a : ℝ) ≤
            ((Bmax : ℝ) + (Amax : ℝ) + 1) * ((Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1) :=
          (div_le_self (by positivity) ha1R).trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        dsimp only [Dbound]; push_cast; linarith
      have hL_abs : |((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)| ≤ (Dbound : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))]
        have h1 : |(b : ℝ) - (a : ℝ)| ≤ (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_sub (b : ℝ) (a : ℝ); rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at this; linarith
        have h2 : |(c : ℝ) - (b : ℝ) + (a : ℝ)| ≤ (Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le ((c : ℝ) - (b : ℝ)) (a : ℝ); have := abs_sub (c : ℝ) (b : ℝ)
          rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at *; linarith
        have hdiv : |(b : ℝ) - (a : ℝ)| * |(c : ℝ) - (b : ℝ) + (a : ℝ)| / (a : ℝ) ≤
            ((Bmax : ℝ) + (Amax : ℝ) + 1) * ((Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1) :=
          (div_le_self (by positivity) ha1R).trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        dsimp only [Dbound]; push_cast; linarith
      have h1 := (abs_le.mp hL_abs).1; have h2 := (abs_le.mp hU_abs).2
      exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith), Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((a, b), (c, d)), ?_, rfl⟩, hg⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_leA⟩,
      Finset.mem_Icc.mpr hb_leB⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc_int, Finset.mem_Icc.mpr hd_int⟩⟩
  let Tneg : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧
        cubicIrred f ∧ -((Y : ℤ)) ≤ cubicDisc f ∧ cubicDisc f < 0}
  have hTsub : Tneg ⊆ cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ)) := by
    rintro O ⟨f, rfl, hirr, hge, hneg⟩
    obtain ⟨g, θ, B, C, heq, ha, hge', hneg', hBa, haC, hb, hc, hd, hdisc⟩ := exists_reduced_neg Y f hirr hge hneg
    exact ⟨g, hred_mem g ⟨ha, hge', hneg', θ, B, C, hBa, haC, hb, hc, hd, hdisc⟩, (cubicOrbit_eq_of_equiv heq).symm⟩
  have hTfin : Tneg.Finite := (Red.finite_toSet.image _).subset hTsub
  have hTcard_le : (Tneg.ncard : ℝ) ≤ (Red.card : ℝ) := by
    have h1 : Tneg.ncard ≤ (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard :=
      Set.ncard_le_ncard hTsub (Red.finite_toSet.image _)
    have h2 : (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard ≤ (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard :=
      Set.ncard_image_le Red.finite_toSet
    have h3 : (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard = Red.card := Set.ncard_coe_finset Red
    exact_mod_cast (h1.trans (h2.trans_eq h3))
  refine ⟨hTfin, hTcard_le.trans ?_⟩
  let R1 := Red.filter fun f => f.2.1.natAbs ≤ 12 * f.1.toNat
  let R23 := Red.filter fun f => ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat)
  let R2 := R23.filter fun f => (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ))
  let R3 := R23.filter fun f => ¬ ((f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))
  have hRed_split : (Red.card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) + (R3.card : ℝ) := by
    have h1 := card_filter_add_not Red (fun f => f.2.1.natAbs ≤ 12 * f.1.toNat)
    have h2 := card_filter_add_not R23 (fun f => (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))
    change R1.card + R23.card = Red.card at h1
    change R2.card + R3.card = R23.card at h2
    exact_mod_cast (by omega : Red.card = R1.card + R2.card + R3.card)
  have hB1 := neg_bound_R1 Y hY R1 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  have hB2 := neg_bound_R2 Y hY R2 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  have hB3 := neg_bound_R3 Y hY R3 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  linarith

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H3 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3.main_H3
