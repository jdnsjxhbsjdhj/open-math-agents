import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reciprocal hexagonal-product splitting reduction for MathOverflow 503713.

This reduction transforms the rational triangular Euler-Lagrange existence problem
OMA.R_mo_503713_R1_H2_R1.H3 into a single pure integer polynomial splitting identity
with no rationals, no division, no triangular-number constraint, and no divided differences:
  1 - X * A * (2 * A + 1) = prod_i (1 - t_i * X)
for an integer polynomial A of degree at most n and 2n+1 distinct nonzero integers t_i.

The reduction splits OMA.R_mo_503713_R1_H2_R1.H3 into three hypotheses:
  H1: Every nonzero integer root t_i of X^(2n+1) - X^n * S - 2 * S^2 = prod_i (X - t_i)
      is automatically a triangular number t_i = y_i * (y_i + 1) / 2 with y_i not in {0, -1}
      and 2 * S(t_i) = y_i * t_i^n.
  H2: Degree reversal converts 1 - X * A * (2 * A + 1) = prod_i (1 - t_i * X) into
      X^(2n+1) - X^n * S - 2 * S^2 = prod_i (X - t_i) with deg S <= n.
  H3: Existence (for every n > 2) of A in Z[X] with deg A <= n and 2n+1 distinct nonzero
      integers t_i such that 1 - X * A * (2 * A + 1) = prod_i (1 - t_i * X).

The companion theorem `necessary` proves OMA.R_mo_503713_R1.H2 -> H3 via Gauss lifting,
2-adic parity factoring over ZMod 2, and polynomial reversal, showing the reduction is lossless.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1
open Polynomial Finset PretzelTriangular

/-- Automatic triangularity of nonzero integer roots: if X^(2n+1) - X^n * S - 2 * S^2 splits
into 2n+1 distinct nonzero integer roots t_i, then each t_i is a triangular number
y_i * (y_i + 1) / 2 with y_i not in {0, -1} and 2 * S(t_i) = y_i * t_i^n. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Polynomial ℤ), S.natDegree ≤ n →
    ∀ (t : Fin (2 * n + 1) → ℤ), (∀ i, t i ≠ 0) → Function.Injective t →
      X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2 = ∏ i : Fin (2 * n + 1), (X - C (t i)) →
      ∃ y : Fin (2 * n + 1) → ℤ,
        (∀ i, y i ≠ 0 ∧ y i ≠ -1) ∧
        (∀ i, y i * (y i + 1) / 2 = t i) ∧
        (∀ i, 2 * S.eval (t i) = y i * (t i) ^ n)

/-- Reciprocal reversal equivalence: the hexagonal-product splitting identity
1 - X * A * (2 * A + 1) = prod_i (1 - t_i * X) reverses to the monic splitting identity
X^(2n+1) - X^n * S - 2 * S^2 = prod_i (X - t_i) with deg S <= n. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Polynomial ℤ), A.natDegree ≤ n →
    ∀ (t : Fin (2 * n + 1) → ℤ),
      1 - X * A * (2 * A + 1) = ∏ i : Fin (2 * n + 1), (1 - C (t i) * X) →
      ∃ S : Polynomial ℤ, S.natDegree ≤ n ∧
        X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2 = ∏ i : Fin (2 * n + 1), (X - C (t i))

/-- Pure reciprocal hexagonal-product splitting: for every n > 2 there exist an integer
polynomial A of degree at most n and 2n+1 distinct nonzero integers t_i such that
1 - X * A * (2 * A + 1) = prod_i (1 - t_i * X). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ A : Polynomial ℤ, A.natDegree ≤ n ∧
      ∃ t : Fin (2 * n + 1) → ℤ,
        (∀ i, t i ≠ 0) ∧
        Function.Injective t ∧
        1 - X * A * (2 * A + 1) = ∏ i : Fin (2 * n + 1), (1 - C (t i) * X)

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨A, hAdeg, t, ht0, htinj, hAeq⟩ := h3 n hn
  obtain ⟨S, hSdeg, hSeq⟩ := h2 n A hAdeg t hAeq
  obtain ⟨y, hy_ne, hy_tri, hy_eval⟩ := h1 n S hSdeg t ht0 htinj hSeq
  have htri_inj : Function.Injective (fun i => y i * (y i + 1) / 2) := by
    intro i j hij
    apply htinj
    rw [← hy_tri i, ← hy_tri j]
    exact hij
  refine ⟨y, hy_ne, htri_inj, ?_⟩
  let R : Polynomial ℚ := (X ^ n + 4 * S).map (Int.castRingHom ℚ)
  have hRdeg : R.natDegree ≤ n := by
    dsimp [R]
    calc
      ((X ^ n + 4 * S : Polynomial ℤ).map (Int.castRingHom ℚ)).natDegree
          ≤ (X ^ n + 4 * S : Polynomial ℤ).natDegree := Polynomial.natDegree_map_le
      _ ≤ max (X ^ n : Polynomial ℤ).natDegree (4 * S : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_add_le _ _
      _ ≤ n := by
            refine max_le (by simp) ?_
            calc
              (4 * S : Polynomial ℤ).natDegree
                  ≤ (4 : Polynomial ℤ).natDegree + S.natDegree := Polynomial.natDegree_mul_le
              _ ≤ n := by simp [hSdeg]
  have hReval : ∀ i, R.eval ((t i : ℤ) : ℚ) = (((2 * y i + 1) * (t i) ^ n : ℤ) : ℚ) := by
    intro i
    dsimp [R]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simp only [Int.cast_id, eq_intCast]
    have hev : (X ^ n + 4 * S : Polynomial ℤ).eval (t i) = (2 * y i + 1) * (t i) ^ n := by
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
      have h2 := hy_eval i
      linarith
    exact_mod_cast hev
  intro d hd
  have hfd : (R * X ^ d).natDegree < 2 * n := by
    calc
      (R * X ^ d).natDegree ≤ R.natDegree + (X ^ d : Polynomial ℚ).natDegree :=
        Polynomial.natDegree_mul_le
      _ = R.natDegree + d := by rw [Polynomial.natDegree_X_pow]
      _ < 2 * n := by omega
  have htQ_inj : Function.Injective (fun i : Fin (2 * n + 1) => ((t i : ℤ) : ℚ)) :=
    fun i j hij => htinj (Int.cast_injective hij)
  have hv := euler_vanishing n (fun i => ((t i : ℤ) : ℚ)) htQ_inj (R * X ^ d) hfd
  have hrewrite :
      (∑ i : Fin (2 * n + 1),
        (((2 * y i + 1) * (y i * (y i + 1) / 2) ^ (n + d) : ℤ) : ℚ) /
          ∏ j ∈ Finset.univ.erase i,
            (((y i * (y i + 1) / 2 : ℤ) : ℚ) - ((y j * (y j + 1) / 2 : ℤ) : ℚ))) =
      ∑ i : Fin (2 * n + 1),
        (R * X ^ d).eval ((t i : ℤ) : ℚ) /
          ∏ j ∈ Finset.univ.erase i, (((t i : ℤ) : ℚ) - ((t j : ℤ) : ℚ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy_tri i]
    congr 1
    · rw [eval_mul, hReval i, eval_pow, eval_X]
      push_cast
      rw [pow_add, mul_assoc]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hy_tri j]
  rw [hrewrite, hv]

private theorem int_sq_dvd_imp_dvd {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

private theorem lift_poly_of_sq_map (R : Polynomial ℚ) (G : Polynomial ℤ)
    (hsq : R ^ 2 = G.map (Int.castRingHom ℚ)) :
    ∃ Rz : Polynomial ℤ, Rz.map (Int.castRingHom ℚ) = R := by
  let r' : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) R
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) R
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hb_map : r'.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * R := by
    simpa [Algebra.smul_def, Polynomial.C_mul'] using hb_eq
  have hsqZ : r' ^ 2 = C ((b : ℤ) ^ 2) * G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hb_map, mul_pow, hsq, Polynomial.map_mul, Polynomial.map_C, map_pow]
    simp
  have hdvd_sq : (b : ℤ) ^ 2 ∣ (r' ^ 2).content := by
    rw [Polynomial.dvd_content_iff_C_dvd, hsqZ]
    exact dvd_mul_right _ _
  have hcont_sq : (r' ^ 2).content = r'.content ^ 2 := by
    rw [sq, sq, Polynomial.content_mul]
  rw [hcont_sq] at hdvd_sq
  have hdvd : (b : ℤ) ∣ r'.content := int_sq_dvd_imp_dvd hdvd_sq
  obtain ⟨Rz, hRz⟩ := Polynomial.dvd_content_iff_C_dvd.mp hdvd
  refine ⟨Rz, ?_⟩
  have h1 : C ((b : ℤ) : ℚ) * Rz.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * R := by
    rw [← hb_map, hRz, Polynomial.map_mul, Polynomial.map_C]
    simp only [Int.coe_castRingHom]
  have hCne : C ((b : ℤ) : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hb0)
  exact mul_left_cancel₀ hCne h1

private theorem even_poly_of_map_zmod2 {p : Polynomial ℤ}
    (hp : p.map (Int.castRingHom (ZMod 2)) = 0) : ∃ q : Polynomial ℤ, p = 2 * q := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k / 2) * X ^ k, ?_⟩
  ext k
  have hk0 : ((p.coeff k : ℤ) : ZMod 2) = 0 := by
    have := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k) hp
    simpa [Polynomial.coeff_map] using this
  have hdvd : (2 : ℤ) ∣ p.coeff k := (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff k) 2).mp hk0
  simp only [Polynomial.coeff_ofNat_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hle : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      exact (Int.mul_ediv_cancel' hdvd).symm
    · intro b _ hb
      simp [hb.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hz : ∀ b ∈ Finset.range (p.natDegree + 1), (if k = b then p.coeff b / 2 else 0) = 0 := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero hz, mul_zero]

private noncomputable def revP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

private theorem coeff_revP (d : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (revP d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  dsimp [revP]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

private theorem natDegree_revP_le (d : ℕ) (p : Polynomial ℤ) : (revP d p).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_revP, if_neg (by omega)]

private theorem revP_sub (d : ℕ) (p q : Polynomial ℤ) :
    revP d (p - q) = revP d p - revP d q := by
  ext k
  simp only [coeff_revP, Polynomial.coeff_sub]
  split_ifs <;> ring

private theorem revP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    revP (d₁ + d₂) (p * q) = revP d₁ p * revP d₂ q := by
  ext k
  by_cases hle : k ≤ d₁ + d₂
  · rw [coeff_revP, if_pos hle, Polynomial.coeff_mul, Polynomial.coeff_mul]
    let sL := (Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k)).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    let sR := (Finset.HasAntidiagonal.antidiagonal k).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    have hL :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k), p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ sL, p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sL, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : p.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hp0, zero_mul]
      · have hq0 : q.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq0, mul_zero]
    have hR :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (revP d₁ p).coeff x.1 * (revP d₂ q).coeff x.2 =
          ∑ x ∈ sR, (revP d₁ p).coeff x.1 * (revP d₂ q).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sR, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : (revP d₁ p).coeff x.1 = 0 := by rw [coeff_revP, if_neg (by omega)]
        rw [hp0, zero_mul]
      · have hq0 : (revP d₂ q).coeff x.2 = 0 := by rw [coeff_revP, if_neg (by omega)]
        rw [hq0, mul_zero]
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [sL, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
      refine ⟨(d₁ - y.1, d₂ - y.2), ⟨by omega, by omega, by omega⟩, ?_⟩
      ext <;> simp <;> omega
    · intro x hx
      simp only [sL, Finset.mem_filter] at hx
      rw [coeff_revP, if_pos (by omega), coeff_revP, if_pos (by omega)]
      congr 2 <;> omega
  · rw [coeff_revP, if_neg hle]
    have hdeg : (revP d₁ p * revP d₂ q).natDegree ≤ d₁ + d₂ := by
      calc
        (revP d₁ p * revP d₂ q).natDegree
            ≤ (revP d₁ p).natDegree + (revP d₂ q).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d₁ + d₂ := Nat.add_le_add (natDegree_revP_le d₁ p) (natDegree_revP_le d₂ q)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem revP_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    revP s.card (∏ i ∈ s, f i) = ∏ i ∈ s, revP 1 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp only [Finset.card_empty, Finset.prod_empty, coeff_revP, Polynomial.coeff_one]
    split_ifs <;> omega
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i).natDegree ≤ s.card := by
      calc
        (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = s.card := by simp
    have hadd : s.card + 1 = 1 + s.card := Nat.add_comm _ _
    rw [hadd, revP_mul 1 s.card (f a) (∏ i ∈ s, f i) hfa hfs]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem necessary : OMA.R_mo_503713_R1.H2 → H3 := by
  intro h n hn
  obtain ⟨b, hgood, hbinj, Q, hQdeg, hQsq⟩ := h n hn
  have hb8 : ∀ i, (8 : ℤ) ∣ (b i) ^ 2 - 1 := by
    intro i
    obtain ⟨k, hk⟩ := (hgood i).1
    have h2 : (2 : ℤ) ∣ k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (2 * m + 1), ?_⟩; rw [hm]; ring
      · refine ⟨(2 * m + 1) * (m + 1), ?_⟩; rw [hm]; ring
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, ?_⟩
    rw [hk]
    linarith [sq (2 * k + 1)]
  let t : Fin (2 * n + 1) → ℤ := fun i => ((b i) ^ 2 - 1) / 8
  have ht_mul : ∀ i, 8 * t i + 1 = (b i) ^ 2 := by
    intro i
    have h8 := Int.mul_ediv_cancel' (hb8 i)
    dsimp [t]
    omega
  have ht0 : ∀ i, t i ≠ 0 := by
    intro i
    have hgt := (hgood i).2
    have h8 := ht_mul i
    nlinarith
  have htinj : Function.Injective t := by
    intro i j hij
    have hsq : (b i) ^ 2 = (b j) ^ 2 := by
      have hi := ht_mul i
      have hj := ht_mul j
      rw [hij] at hi
      omega
    have hbi := (hgood i).2
    have hbj := (hgood j).2
    apply hbinj
    nlinarith
  let Rq : Polynomial ℚ := C ((8 : ℚ) ^ n)⁻¹ * (Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)
  have hRq_deg : Rq.natDegree ≤ n := by
    dsimp [Rq]
    calc
      (C ((8 : ℚ) ^ n)⁻¹ * (Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)).natDegree
          ≤ (C ((8 : ℚ) ^ n)⁻¹).natDegree + ((Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + (Q.map (Int.castRingHom ℚ)).natDegree * (1 + 8 * X : Polynomial ℚ).natDegree := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left Polynomial.natDegree_comp_le 0
      _ ≤ 0 + Q.natDegree * 1 := by
            have h18 : (1 + 8 * X : Polynomial ℚ).natDegree ≤ 1 := by
              calc
                (1 + 8 * X : Polynomial ℚ).natDegree
                    ≤ max (1 : Polynomial ℚ).natDegree (8 * X : Polynomial ℚ).natDegree :=
                      Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by
                      simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                      calc
                        (8 * X : Polynomial ℚ).natDegree
                            ≤ (8 : Polynomial ℚ).natDegree + (X : Polynomial ℚ).natDegree :=
                              Polynomial.natDegree_mul_le
                        _ = 1 := by simp
            exact Nat.add_le_add_left (Nat.mul_le_mul Polynomial.natDegree_map_le h18) 0
      _ ≤ n := by omega
  let G : Polynomial ℤ := (1 + 8 * X) * X ^ (2 * n) - 8 * ∏ i : Fin (2 * n + 1), (X - C (t i))
  have hRq_sq : Rq ^ 2 = G.map (Int.castRingHom ℚ) := by
    have hQcomp := congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℚ)).comp (1 + 8 * X)) hQsq
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_prod, Polynomial.map_C,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.prod_comp, Polynomial.C_comp, Int.coe_castRingHom] at hQcomp
    have hprod :
        (∏ i : Fin (2 * n + 1), (C (((b i) ^ 2 : ℤ) : ℚ) - (1 + 8 * X))) =
          -(C ((8 : ℚ) ^ (2 * n + 1)) * ∏ i : Fin (2 * n + 1), (X - C ((t i : ℤ) : ℚ))) := by
      have hfac : ∀ i : Fin (2 * n + 1),
          (C (((b i) ^ 2 : ℤ) : ℚ) - (1 + 8 * X)) =
            C (-8 : ℚ) * (X - C ((t i : ℤ) : ℚ)) := by
        intro i
        have hbi : (((b i) ^ 2 : ℤ) : ℚ) = 8 * (t i : ℚ) + 1 := by
          exact_mod_cast (ht_mul i).symm
        rw [hbi]
        simp only [map_add, map_mul, map_ofNat, map_one, map_neg]
        ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← map_pow]
      have hpow : (-8 : ℚ) ^ (2 * n + 1) = -((8 : ℚ) ^ (2 * n + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul]
      rw [hpow, map_neg, neg_mul]
    rw [hprod] at hQcomp
    have h8ne : (C ((8 : ℚ) ^ n) : Polynomial ℚ) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      exact Polynomial.C_ne_zero.mpr (pow_ne_zero n (by norm_num))
    have hmul : C ((8 : ℚ) ^ n) ^ 2 * Rq ^ 2 = C ((8 : ℚ) ^ n) ^ 2 * G.map (Int.castRingHom ℚ) := by
      have hRq_clear : C ((8 : ℚ) ^ n) * Rq = (Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X) := by
        dsimp [Rq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), map_one, one_mul]
      rw [← mul_pow, hRq_clear]
      have hsub : (1 + 8 * X - 1 : Polynomial ℚ) = C (8 : ℚ) * X := by
        simp only [map_ofNat]; ring
      rw [hsub, mul_pow, ← map_pow] at hQcomp
      have hQcomp' :
          ((Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)) ^ 2 =
            (1 + 8 * X) * (C ((8 : ℚ) ^ (2 * n)) * X ^ (2 * n)) -
              C ((8 : ℚ) ^ (2 * n + 1)) * ∏ i : Fin (2 * n + 1), (X - C ((t i : ℤ) : ℚ)) := by
        linear_combination hQcomp
      rw [hQcomp']
      dsimp [G]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_prod,
        Polynomial.map_C, Int.coe_castRingHom]
      have h8pow1 : (C ((8 : ℚ) ^ n) : Polynomial ℚ) ^ 2 = C ((8 : ℚ) ^ (2 * n)) := by
        rw [← map_pow, ← pow_mul, Nat.mul_comm n 2]
      have h8pow2 : (C ((8 : ℚ) ^ (2 * n + 1)) : Polynomial ℚ) = C ((8 : ℚ) ^ n) ^ 2 * 8 := by
        rw [h8pow1, pow_succ, map_mul, map_ofNat]
      rw [h8pow1, h8pow2, h8pow1]
      ring
    exact mul_left_cancel₀ h8ne hmul
  obtain ⟨Rz, hRz_map⟩ := lift_poly_of_sq_map Rq G hRq_sq
  have hRz_deg : Rz.natDegree ≤ n := by
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have hdeg_eq : (Rz.map (Int.castRingHom ℚ)).natDegree = Rz.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj Rz
    rw [← hdeg_eq, hRz_map]
    exact hRq_deg
  have hRz_sq : Rz ^ 2 = G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hRz_map, hRq_sq]
  let D : Polynomial ℤ := X ^ (2 * n + 1) - ∏ i : Fin (2 * n + 1), (X - C (t i))
  have hdiff : (Rz - X ^ n) * (Rz + X ^ n) = 8 * D := by
    have h1 : (Rz - X ^ n) * (Rz + X ^ n) = Rz ^ 2 - X ^ (2 * n) := by
      rw [pow_mul']
      ring
    rw [h1, hRz_sq]
    dsimp [G, D]
    rw [pow_succ']
    ring
  have hmod2_1 : (Rz - X ^ n).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hsq0 : ((Rz - X ^ n).map (Int.castRingHom (ZMod 2))) ^ 2 = 0 := by
      have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hdiff
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat] at hm
      have h8z : (8 : Polynomial (ZMod 2)) = 0 := by
        rw [show (8 : Polynomial (ZMod 2)) = C (8 : ZMod 2) from rfl,
          show (8 : ZMod 2) = 0 from rfl, map_zero]
      have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from rfl,
          show (2 : ZMod 2) = 0 from rfl, map_zero]
      rw [h8z, zero_mul] at hm
      have heq : Rz.map (Int.castRingHom (ZMod 2)) + X ^ n =
          Rz.map (Int.castRingHom (ZMod 2)) - X ^ n := by
        have : (X ^ n : Polynomial (ZMod 2)) + X ^ n = 0 := by
          calc
            (X ^ n : Polynomial (ZMod 2)) + X ^ n = 2 * X ^ n := by ring
            _ = 0 := by rw [h2z, zero_mul]
        linear_combination this
      rw [heq, ← sq] at hm
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using hm
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨U, hU⟩ := even_poly_of_map_zmod2 hmod2_1
  have hU_eq : U * (U + X ^ n) = 2 * D := by
    have h4 : (4 : Polynomial ℤ) * (U * (U + X ^ n)) = 4 * (2 * D) := by
      have hadd : Rz + X ^ n = 2 * (U + X ^ n) := by linear_combination hU
      calc
        4 * (U * (U + X ^ n)) = (2 * U) * (2 * (U + X ^ n)) := by ring
        _ = (Rz - X ^ n) * (Rz + X ^ n) := by rw [← hU, ← hadd]
        _ = 8 * D := hdiff
        _ = 4 * (2 * D) := by ring
    exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℤ) ≠ 0) h4
  have hmod2_2 : U.map (Int.castRingHom (ZMod 2)) = 0 ∨
      (U + X ^ n).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hU_eq
    simp only [Polynomial.map_mul, Polynomial.map_ofNat] at hm
    have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from rfl,
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [h2z, zero_mul] at hm
    exact mul_eq_zero.mp hm
  have hS_exists : ∃ S : Polynomial ℤ, S.natDegree ≤ n ∧
      X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2 = ∏ i : Fin (2 * n + 1), (X - C (t i)) := by
    have hfrom : ∀ S : Polynomial ℤ, (4 * S = Rz - X ^ n ∨ 4 * S = -Rz - X ^ n) →
        S.natDegree ≤ n ∧
          X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2 = ∏ i : Fin (2 * n + 1), (X - C (t i)) := by
      intro S hS
      have hSdeg : S.natDegree ≤ n := by
        have h4S : (4 * S).natDegree = S.natDegree := by
          rw [show (4 : Polynomial ℤ) = C 4 from rfl, Polynomial.natDegree_C_mul (by norm_num)]
        rw [← h4S]
        rcases hS with h4 | h4
        · rw [h4]
          exact (Polynomial.natDegree_sub_le Rz (X ^ n)).trans (max_le hRz_deg (by simp))
        · rw [h4]
          exact (Polynomial.natDegree_sub_le (-Rz) (X ^ n)).trans
            (max_le (by simpa using hRz_deg) (by simp))
      refine ⟨hSdeg, ?_⟩
      have hsqS : Rz ^ 2 = (X ^ n + 4 * S) ^ 2 := by
        rcases hS with h4 | h4
        · have : Rz = X ^ n + 4 * S := by linear_combination -h4
          rw [this]
        · have : Rz = -(X ^ n + 4 * S) := by linear_combination h4
          rw [this, neg_sq]
      have h8eq : (8 : Polynomial ℤ) * (X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2) =
          8 * ∏ i : Fin (2 * n + 1), (X - C (t i)) := by
        have h1 : (X ^ n + 4 * S) ^ 2 = G := hsqS.symm.trans hRz_sq
        dsimp [G] at h1
        have hpow : (X : Polynomial ℤ) ^ (2 * n) = (X ^ n) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm n 2]
        have hpow1 : (X : Polynomial ℤ) ^ (2 * n + 1) = X * (X ^ n) ^ 2 := by
          rw [pow_succ', hpow]
        rw [hpow] at h1
        rw [hpow1]
        linear_combination -h1
      exact mul_left_cancel₀ (by norm_num : (8 : Polynomial ℤ) ≠ 0) h8eq
    rcases hmod2_2 with hU0 | hUX0
    · obtain ⟨S, hS⟩ := even_poly_of_map_zmod2 hU0
      refine ⟨S, hfrom S (Or.inl ?_)⟩
      linear_combination -hU - 2 * hS
    · obtain ⟨W, hW⟩ := even_poly_of_map_zmod2 hUX0
      refine ⟨-W, hfrom (-W) (Or.inr ?_)⟩
      linear_combination hU + 2 * hW
  obtain ⟨S, hSdeg, hSeq⟩ := hS_exists
  let A : Polynomial ℤ := revP n S
  refine ⟨A, natDegree_revP_le n S, t, ht0, htinj, ?_⟩
  have hrev := congrArg (revP (2 * n + 1)) hSeq
  have hRHS : revP (2 * n + 1) (∏ i : Fin (2 * n + 1), (X - C (t i))) =
      ∏ i : Fin (2 * n + 1), (1 - C (t i) * X) := by
    have hrev_prod := revP_prod (Finset.univ : Finset (Fin (2 * n + 1)))
      (fun i => X - C (t i)) (fun i _ => (Polynomial.natDegree_sub_le X (C (t i))).trans (by simp))
    simp only [Finset.card_univ, Fintype.card_fin] at hrev_prod
    rw [hrev_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    ext k
    rw [coeff_revP]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
    rcases k with _ | _ | k <;> simp
  have hLHS : revP (2 * n + 1) (X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2) =
      1 - X * A * (2 * A + 1) := by
    rw [revP_sub, revP_sub]
    have h1 : revP (2 * n + 1) (X ^ (2 * n + 1)) = 1 := by
      ext k
      rw [coeff_revP, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      split_ifs <;> omega
    have h2 : revP (2 * n + 1) (X ^ n * S) = X * A := by
      have hsplit : 2 * n + 1 = (n + 1) + n := by omega
      rw [hsplit, revP_mul (n + 1) n (X ^ n) S (by simp) hSdeg]
      have hXn : revP (n + 1) (X ^ n) = X := by
        ext k
        rw [coeff_revP, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        split_ifs <;> omega
      rw [hXn]
    have h3 : revP (2 * n + 1) (2 * S ^ 2) = 2 * X * A ^ 2 := by
      have hsplit : 2 * n + 1 = 1 + (n + n) := by omega
      have hS2deg : (S ^ 2).natDegree ≤ n + n := by
        calc
          (S ^ 2).natDegree ≤ 2 * S.natDegree := Polynomial.natDegree_pow_le
          _ ≤ n + n := by omega
      have h2deg : (2 : Polynomial ℤ).natDegree ≤ 1 := by simp
      rw [hsplit, revP_mul 1 (n + n) 2 (S ^ 2) h2deg hS2deg]
      have h2rev : revP 1 (2 : Polynomial ℤ) = 2 * X := by
        ext k
        rw [coeff_revP]
        rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      have hS2rev : revP (n + n) (S ^ 2) = A ^ 2 := by
        rw [sq, sq, revP_mul n n S S hSdeg hSdeg]
      rw [h2rev, hS2rev]
    rw [h1, h2, h3]
    ring
  rw [hLHS, hRHS] at hrev
  exact hrev

end OMA.R_mo_503713_R1_H2_R1_H3_R1
