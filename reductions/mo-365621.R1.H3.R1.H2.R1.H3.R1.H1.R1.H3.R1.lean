import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Character orthogonality, primitive-character reduction, and truncated Perron reduction
for mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.

We reduce the uniform power-saving Chebyshev error in arithmetic progressions up to
Q2(N) = floor(N^(1/8)):
  |psi(x; q, r) - x / phi(q)| <= C * N^(17/32)
to three hypotheses at vertical line c(N) = 1 + 1 / log(N + 2) and height T(N) = N^(1/2):
  H1: Effective truncated Perron formula for twisted von Mangoldt sums psi(x, chi)
      at half-integer y = x + 1/2 (unconditional);
  H2: Truncated Perron integral bound for -zeta'/zeta against the residue x + 1/2;
  H3: Truncated Perron integral bound for -L'/L(s, chi) over primitive characters chi
      of conductor 2 <= d <= Q2(N).

Inside this reduction we prove unconditionally:
  1. Exact Dirichlet character orthogonality decomposing psi(x; q, r) over chi mod q.
  2. Elementary prime-power non-coprime stripping bound
     sum_{m <= x, not Coprime m q} Lambda(m) <= q.primeFactors.card * log x <= 4 * N^(17/32).
  3. Reduction of every non-principal character chi mod q to its primitive character
     chi.primitiveCharacter of conductor 2 <= d <= Q2(N) with error bounded by
     non-coprime stripping.
  4. Combination of H1, H2, H3 into OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

/-- Hypothesis 1: Unconditional effective truncated Perron formula for twisted Chebyshev sums
at y = x + 1/2, c(N) = 1 + 1 / log(N + 2), and T(N) = N^(1/2). -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (d : ℕ) [NeZero d],
      ∀ χ : DirichletCharacter ℂ d,
        ∀ x ∈ Finset.Icc 1 N,
          ‖(∑ m ∈ Finset.Icc 1 x,
              (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d)) -
            (1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
                (-deriv (DirichletCharacter.LFunction χ)
                    (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  DirichletCharacter.LFunction χ
                    (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                  (((x : ℝ) + 1 / 2 : ℝ) : ℂ) ^
                    (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * (N : ℝ) ^ ((17 : ℝ) / 32)

/-- Hypothesis 2: Truncated Perron integral bound for -zeta'/zeta against residue x + 1/2. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ x ∈ Finset.Icc 1 N,
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
            (-deriv riemannZeta
                (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              riemannZeta
                (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (((x : ℝ) + 1 / 2 : ℝ) : ℂ) ^
                (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (((x : ℝ) + 1 / 2 : ℝ) : ℂ)‖ ≤
        C * (N : ℝ) ^ ((17 : ℝ) / 32)

/-- Hypothesis 3: Truncated Perron integral bound for primitive Dirichlet L-functions
of conductor 2 <= d <= floor(N^(1/8)). -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (d : ℕ) [NeZero d],
      d ∈ Finset.Icc 2 (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ x ∈ Finset.Icc 1 N,
            ‖(1 / (2 * (Real.pi : ℂ))) *
                ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
                  (-deriv (DirichletCharacter.LFunction χ)
                      (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                    DirichletCharacter.LFunction χ
                      (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                    (((x : ℝ) + 1 / 2 : ℝ) : ℂ) ^
                      (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                    (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * (N : ℝ) ^ ((17 : ℝ) / 32)

section Helpers

private def secCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt N))

private noncomputable def twistedPsi {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d)

private noncomputable def psiSum (x : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt m

private noncomputable def nonCoprimeSum (q x : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
    ArithmeticFunction.vonMangoldt m

private noncomputable def perronIntegral {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (N x : ℕ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
      (-deriv (DirichletCharacter.LFunction χ)
          (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ
          (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        (((x : ℝ) + 1 / 2 : ℝ) : ℂ) ^
          (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)

private lemma secCutoff_pow_eight_le (N : ℕ) : (secCutoff N) ^ 8 ≤ N := by
  unfold secCutoff
  set a := Nat.sqrt N
  set b := Nat.sqrt a
  set c := Nat.sqrt b
  have hc : c ^ 2 ≤ b := by
    simpa [sq] using Nat.sqrt_le b
  have hb : b ^ 2 ≤ a := by
    simpa [sq] using Nat.sqrt_le a
  have ha : a ^ 2 ≤ N := by
    simpa [sq] using Nat.sqrt_le N
  have h1 : c ^ 4 ≤ a := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hc 2
      _ ≤ a := hb
  calc c ^ 8 = (c ^ 4) ^ 2 := by ring
    _ ≤ a ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ N := ha

private lemma secCutoff_le_rpow (N : ℕ) :
    (secCutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
  have hpow : ((secCutoff N : ℝ) ^ (8 : ℕ)) ≤ (N : ℝ) := by
    exact_mod_cast secCutoff_pow_eight_le N
  have h1 : ((secCutoff N : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
  norm_num at h1
  exact h1

private lemma prime_pow_minFac {m : ℕ} (hm : IsPrimePow m) :
    ∃ k : ℕ, 1 ≤ k ∧ m = m.minFac ^ k := by
  rw [isPrimePow_nat_iff] at hm
  rcases hm with ⟨p, k, hp, hk, rfl⟩
  have hmin : (p ^ k).minFac = p := by
    have hpow_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hp_min : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : (p ^ k).minFac ∣ p := hp_min.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact ((hp.dvd_iff_eq hp_min.ne_one).mp h2).symm
  exact ⟨k, hk, by rw [hmin]⟩

private lemma nonCoprimeSum_le (q x : ℕ) (hq : 1 ≤ q) (hx : 1 ≤ x) :
    nonCoprimeSum q x ≤ (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
  unfold nonCoprimeSum
  have hqne : q ≠ 0 := by omega
  have hxne : x ≠ 0 := by omega
  have hsub :
      ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
          ArithmeticFunction.vonMangoldt m ≤
        ∑ p ∈ q.primeFactors,
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p),
            Real.log (p : ℝ) := by
    have hsplit :
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
            ArithmeticFunction.vonMangoldt m =
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q ∧ IsPrimePow m),
            Real.log (m.minFac : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hnc : ¬ Nat.Coprime m q
      · by_cases hpp : IsPrimePow m
        · simp [hnc, hpp, ArithmeticFunction.vonMangoldt_apply]
        · simp [hnc, hpp, ArithmeticFunction.vonMangoldt_apply]
      · simp [hnc]
    rw [hsplit]
    have hfiber :
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q ∧ IsPrimePow m),
            Real.log (m.minFac : ℝ) =
          ∑ p ∈ q.primeFactors,
            ∑ m ∈ ((Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q ∧ IsPrimePow m)).filter
                (fun m => m.minFac = p),
              Real.log (p : ℝ) := by
      have hmaps : ∀ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q ∧ IsPrimePow m),
          m.minFac ∈ q.primeFactors := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨k, hk, hmk⟩ := prime_pow_minFac hm.2.2
        have hp : m.minFac.Prime := by
          have hm1 : m ≠ 1 := hm.2.2.ne_one
          exact Nat.minFac_prime hm1
        have hdvd : m.minFac ∣ q := by
          by_contra hndvd
          have hcop_p : Nat.Coprime m.minFac q := (hp.coprime_iff_not_dvd).mpr hndvd
          have hcop_m : Nat.Coprime m q := by
            rw [hmk]
            exact hcop_p.pow_left k
          exact hm.2.1 hcop_m
        exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hqne⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      rw [hm.2]
    rw [hfiber]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hlog_nn)
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1.1, hm.1.2.2, hm.2⟩
  refine le_trans hsub ?_
  calc ∑ p ∈ q.primeFactors,
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p),
          Real.log (p : ℝ)
      ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p)).card ≤
            Nat.log p x := by
          have hsub_img :
              (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p) ⊆
                (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k) := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            obtain ⟨k, hk, hmk⟩ := prime_pow_minFac hm.2.1
            rw [hm.2.2] at hmk
            have hk_le : k ≤ Nat.log p x :=
              Nat.le_log_of_pow_le hp_prime.one_lt (by rw [← hmk]; exact hm.1.2)
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, hmk.symm⟩
          calc ((Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p)).card
              ≤ ((Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k)).card :=
                Finset.card_le_card hsub_img
            _ ≤ (Finset.Icc 1 (Nat.log p x)).card := Finset.card_image_le
            _ = Nat.log p x := by simp
        have hcard_r : (((Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p)).card : ℝ) ≤
            (Nat.log p x : ℝ) := by exact_mod_cast hcard
        have hpow_le : ((p ^ Nat.log p x : ℕ) : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self p hxne
        have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p x : ℕ) : ℝ) := by
          have : 0 < p ^ Nat.log p x := pow_pos hp_prime.pos _
          exact_mod_cast this
        calc (((Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p)).card : ℝ) *
              Real.log (p : ℝ)
            ≤ (Nat.log p x : ℝ) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_r hlog_nn
          _ = Real.log ((p : ℝ) ^ Nat.log p x) := (Real.log_pow (p : ℝ) (Nat.log p x)).symm
          _ = Real.log ((p ^ Nat.log p x : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ Real.log (x : ℝ) := Real.log_le_log hpow_pos hpow_le
    _ = (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma nonCoprimeSum_le_four_rpow {N q x : ℕ} (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hq2 : q ≤ secCutoff N) (hx1 : 1 ≤ x) (hx2 : x ≤ N) :
    nonCoprimeSum q x ≤ 4 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hcard : q.primeFactors.card ≤ q := by
    have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, Nat.le_of_dvd (by omega) hp_dvd⟩
    calc q.primeFactors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
      _ = q := by simp
  have hq_rpow : (q.primeFactors.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    have h2 : (q : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq2
    exact le_trans h1 (le_trans h2 (secCutoff_le_rpow N))
  have hlog_le : Real.log (x : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlog_xN : Real.log (x : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hxpos (by exact_mod_cast hx2)
    have hrpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
    have hlog_q : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
      Real.log_le_sub_one_of_pos hrpos
    rw [Real.log_rpow hNpos] at hlog_q
    linarith
  have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
  have hstep1 := nonCoprimeSum_le q x hq1 hx1
  have hstep2 : (q.primeFactors.card : ℝ) * Real.log (x : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / 8) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul hq_rpow hlog_le hlog_nn (by positivity)
  have hmul : (N : ℝ) ^ ((1 : ℝ) / 8) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) =
      4 * (N : ℝ) ^ ((3 : ℝ) / 8) := by
    have hadd : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 4) =
        (N : ℝ) ^ ((1 : ℝ) / 8 + (1 : ℝ) / 4) := (Real.rpow_add hNpos _ _).symm
    have hexp : (1 : ℝ) / 8 + (1 : ℝ) / 4 = (3 : ℝ) / 8 := by norm_num
    rw [hexp] at hadd
    linarith
  have hexp_le : (N : ℝ) ^ ((3 : ℝ) / 8) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  linarith

private lemma psi_ap_eq_char_sum {q r x : ℕ} [NeZero q] (hr : r < q) (hcop : Nat.Coprime r q) :
    ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) =
      ((Nat.totient q : ℂ)⁻¹) *
        ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * twistedPsi χ x := by
  have ha : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hswap :
      ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * twistedPsi χ x =
        ∑ m ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt m : ℂ) *
          (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (m : ZMod q)) := by
    unfold twistedPsi
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  rw [hswap]
  have hinner :
      ∑ m ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt m : ℂ) *
          (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (m : ZMod q)) =
        (q.totient : ℂ) *
          ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha (m : ZMod q)]
    have hiff : (r : ZMod q) = (m : ZMod q) ↔ m % q = r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, eq_comm]
    by_cases hmr : m % q = r
    · have hrm : (r : ZMod q) = (m : ZMod q) := hiff.mpr hmr
      simp [hmr, hrm, mul_comm]
    · have hrm : (r : ZMod q) ≠ (m : ZMod q) := fun h => hmr (hiff.mp h)
      simp [hmr, hrm]
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul]

private lemma twistedPsi_one_modOne (x : ℕ) :
    twistedPsi (1 : DirichletCharacter ℂ 1) x = (psiSum x : ℂ) := by
  unfold twistedPsi psiSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : (m : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, map_one, mul_one]

private lemma twistedPsi_one_sub_psiSum {q : ℕ} [NeZero q] (x : ℕ) :
    ‖twistedPsi (1 : DirichletCharacter ℂ q) x - (psiSum x : ℂ)‖ ≤ nonCoprimeSum q x := by
  unfold twistedPsi psiSum nonCoprimeSum
  rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun m _ => ?_
  have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hcop : Nat.Coprime m q
  · have hu : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
    rw [MulChar.one_apply hu, mul_one, sub_self, norm_zero]
    simp [hcop]
  · have hnu : ¬ IsUnit (m : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime m q).mp hu)
    rw [MulChar.map_nonunit _ hnu, mul_zero, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hlam_nn]
    simp [hcop]

private lemma twistedPsi_sub_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ‖twistedPsi χ x - twistedPsi χ.primitiveCharacter x‖ ≤ nonCoprimeSum q x := by
  unfold twistedPsi nonCoprimeSum
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun m _ => ?_
  have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hcop : Nat.Coprime m q
  · have hiscop : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have heq : χ.primitiveCharacter (m : ZMod χ.conductor) = χ (m : ZMod q) := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime hiscop
    rw [heq, sub_self, norm_zero]
    simp [hcop]
  · have hnu : ¬ IsUnit (m : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime m q).mp hu)
    rw [MulChar.map_nonunit _ hnu, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam_nn]
    have hle1 : ‖χ.primitiveCharacter (m : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have hmul : ArithmeticFunction.vonMangoldt m *
        ‖χ.primitiveCharacter (m : ZMod χ.conductor)‖ ≤ ArithmeticFunction.vonMangoldt m := by
      nlinarith
    simpa [hcop] using hmul

private lemma two_le_conductor_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 2 ≤ χ.conductor := by
  have hne0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have hne1 : χ.conductor ≠ 1 := fun h1 =>
    hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h1)
  omega

private lemma norm_char_inv_eq_one {q r : ℕ} [NeZero q] (hcop : Nat.Coprime r q)
    (χ : DirichletCharacter ℂ q) : ‖χ (r : ZMod q)⁻¹‖ = 1 := by
  have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have hinv : (r : ZMod q)⁻¹ = ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have h1 : (r : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      calc (r : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
          = (hu.unit : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hu.unit_spec]
        _ = ((hu.unit * hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := rfl
        _ = 1 := by simp
    have h2 := ZMod.inv_mul_eq_one_of_isUnit hu (r : ZMod q)
    have h3 : (r : ZMod q)⁻¹ * (r : ZMod q) = 1 := h2.mpr rfl
    calc (r : ZMod q)⁻¹
        = (r : ZMod q)⁻¹ * ((r : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
          rw [h1, mul_one]
      _ = ((r : ZMod q)⁻¹ * (r : ZMod q)) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
          rw [mul_assoc]
      _ = ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h3, one_mul]
  rw [hinv]
  exact DirichletCharacter.unit_norm_eq_one χ hu.unit⁻¹

private lemma card_dirichletChar_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ⟨C₃, hC₃⟩
  set K₁ : ℝ := max C₁ 0
  set K₂ : ℝ := max C₂ 0
  set K₃ : ℝ := max C₃ 0
  have hK₁_nn : 0 ≤ K₁ := le_max_right C₁ 0
  have hK₂_nn : 0 ≤ K₂ := le_max_right C₂ 0
  have hK₃_nn : 0 ≤ K₃ := le_max_right C₃ 0
  refine ⟨K₁ + K₂ + K₃ + 5, fun N hN q hq r hr x hx => ?_⟩
  simp only [Finset.mem_Icc] at hq hx
  simp only [Finset.mem_filter, Finset.mem_range] at hr
  have : NeZero q := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) :=
    Real.one_le_rpow hN1 (by norm_num)
  have hNrpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) := by positivity
  have hstrip : nonCoprimeSum q x ≤ 4 * (N : ℝ) ^ ((17 : ℝ) / 32) :=
    nonCoprimeSum_le_four_rpow hN hq.1 hq.2 hx.1 hx.2
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have hphi_pos_r : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  -- Bound for the principal character contribution: ‖twistedPsi 1 x - x‖
  have hprinc : ‖twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ≤
      (K₁ + K₂ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have h1 := twistedPsi_one_sub_psiSum (q := q) x
    have h2 : ‖(psiSum x : ℂ) - perronIntegral (1 : DirichletCharacter ℂ 1) N x‖ ≤
        K₁ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      rw [← twistedPsi_one_modOne x]
      have hraw := hC₁ N hN 1 (1 : DirichletCharacter ℂ 1) x (Finset.mem_Icc.mpr hx)
      have hK : C₁ * (N : ℝ) ^ ((17 : ℝ) / 32) ≤ K₁ * (N : ℝ) ^ ((17 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hNrpow_nn
      exact le_trans hraw hK
    have h3 : ‖perronIntegral (1 : DirichletCharacter ℂ 1) N x - (((x : ℝ) + 1 / 2 : ℝ) : ℂ)‖ ≤
        K₂ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have heq : perronIntegral (1 : DirichletCharacter ℂ 1) N x =
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
              (-deriv riemannZeta
                  (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                riemannZeta
                  (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (((x : ℝ) + 1 / 2 : ℝ) : ℂ) ^
                  (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log ((N : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        unfold perronIntegral
        simp only [DirichletCharacter.LFunction_modOne_eq]
      rw [heq]
      have hraw := hC₂ N hN x (Finset.mem_Icc.mpr hx)
      have hK : C₂ * (N : ℝ) ^ ((17 : ℝ) / 32) ≤ K₂ * (N : ℝ) ^ ((17 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hNrpow_nn
      exact le_trans hraw hK
    have h4 : ‖(((x : ℝ) + 1 / 2 : ℝ) : ℂ) - (x : ℂ)‖ ≤ 1 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have hsub : (((x : ℝ) + 1 / 2 : ℝ) : ℂ) - (x : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hdecomp :
        twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ) =
          (twistedPsi (1 : DirichletCharacter ℂ q) x - (psiSum x : ℂ)) +
          ((psiSum x : ℂ) - perronIntegral (1 : DirichletCharacter ℂ 1) N x) +
          (perronIntegral (1 : DirichletCharacter ℂ 1) N x - (((x : ℝ) + 1 / 2 : ℝ) : ℂ)) +
          ((((x : ℝ) + 1 / 2 : ℝ) : ℂ) - (x : ℂ)) := by ring
    rw [hdecomp]
    have htri1 := norm_add_le
      ((twistedPsi (1 : DirichletCharacter ℂ q) x - (psiSum x : ℂ)) +
        ((psiSum x : ℂ) - perronIntegral (1 : DirichletCharacter ℂ 1) N x) +
        (perronIntegral (1 : DirichletCharacter ℂ 1) N x - (((x : ℝ) + 1 / 2 : ℝ) : ℂ)))
      ((((x : ℝ) + 1 / 2 : ℝ) : ℂ) - (x : ℂ))
    have htri2 := norm_add_le
      ((twistedPsi (1 : DirichletCharacter ℂ q) x - (psiSum x : ℂ)) +
        ((psiSum x : ℂ) - perronIntegral (1 : DirichletCharacter ℂ 1) N x))
      (perronIntegral (1 : DirichletCharacter ℂ 1) N x - (((x : ℝ) + 1 / 2 : ℝ) : ℂ))
    have htri3 := norm_add_le
      (twistedPsi (1 : DirichletCharacter ℂ q) x - (psiSum x : ℂ))
      ((psiSum x : ℂ) - perronIntegral (1 : DirichletCharacter ℂ 1) N x)
    linarith
  -- Bound for every non-principal character χ ≠ 1
  have hnonprinc : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖twistedPsi χ x‖ ≤ (K₁ + K₃ + 4) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    intro χ hχ
    have hd2 : 2 ≤ χ.conductor := two_le_conductor_of_ne_one hχ
    have hd_le : χ.conductor ≤ secCutoff N :=
      le_trans (Nat.le_of_dvd (by omega) χ.conductor_dvd_level) hq.2
    have : NeZero χ.conductor := ⟨by omega⟩
    have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have h1 := twistedPsi_sub_primitive χ x
    have h2 : ‖twistedPsi χ.primitiveCharacter x - perronIntegral χ.primitiveCharacter N x‖ ≤
        K₁ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have hraw := hC₁ N hN χ.conductor χ.primitiveCharacter x (Finset.mem_Icc.mpr hx)
      have hK : C₁ * (N : ℝ) ^ ((17 : ℝ) / 32) ≤ K₁ * (N : ℝ) ^ ((17 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hNrpow_nn
      exact le_trans hraw hK
    have h3 : ‖perronIntegral χ.primitiveCharacter N x‖ ≤ K₃ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have hraw := hC₃ N hN χ.conductor (Finset.mem_Icc.mpr ⟨hd2, hd_le⟩)
        χ.primitiveCharacter hprim x (Finset.mem_Icc.mpr hx)
      have hK : C₃ * (N : ℝ) ^ ((17 : ℝ) / 32) ≤ K₃ * (N : ℝ) ^ ((17 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (le_max_left C₃ 0) hNrpow_nn
      exact le_trans hraw hK
    have hdecomp : twistedPsi χ x =
        (twistedPsi χ x - twistedPsi χ.primitiveCharacter x) +
        (twistedPsi χ.primitiveCharacter x - perronIntegral χ.primitiveCharacter N x) +
        perronIntegral χ.primitiveCharacter N x := by ring
    rw [hdecomp]
    have htri1 := norm_add_le
      ((twistedPsi χ x - twistedPsi χ.primitiveCharacter x) +
        (twistedPsi χ.primitiveCharacter x - perronIntegral χ.primitiveCharacter N x))
      (perronIntegral χ.primitiveCharacter N x)
    have htri2 := norm_add_le
      (twistedPsi χ x - twistedPsi χ.primitiveCharacter x)
      (twistedPsi χ.primitiveCharacter x - perronIntegral χ.primitiveCharacter N x)
    linarith
  -- Combine via orthogonality
  have ha : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
  have h1_inv : (1 : DirichletCharacter ℂ q) (r : ZMod q)⁻¹ = 1 := by
    have hu_inv : IsUnit (r : ZMod q)⁻¹ := by
      have hinv_eq : (r : ZMod q)⁻¹ = ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        have h1 : (r : ZMod q) * ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          calc (r : ZMod q) * ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
              = (ha.unit : ZMod q) * ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [ha.unit_spec]
            _ = ((ha.unit * ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := rfl
            _ = 1 := by simp
        have h3 : (r : ZMod q)⁻¹ * (r : ZMod q) = 1 :=
          (ZMod.inv_mul_eq_one_of_isUnit ha (r : ZMod q)).mpr rfl
        calc (r : ZMod q)⁻¹
            = (r : ZMod q)⁻¹ * ((r : ZMod q) * ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
              rw [h1, mul_one]
          _ = ((r : ZMod q)⁻¹ * (r : ZMod q)) * ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
              rw [mul_assoc]
          _ = ((ha.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h3, one_mul]
      rw [hinv_eq]
      exact Units.isUnit _
    exact MulChar.one_apply hu_inv
  have hdiff_eq :
      (((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)) =
        ((q.totient : ℂ)⁻¹) *
          ((twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              χ (r : ZMod q)⁻¹ * twistedPsi χ x) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, psi_ap_eq_char_sum hr.1 hr.2]
    push_cast
    have hsplit_univ :
        ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * twistedPsi χ x =
          (1 : DirichletCharacter ℂ q) (r : ZMod q)⁻¹ *
            twistedPsi (1 : DirichletCharacter ℂ q) x +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (r : ZMod q)⁻¹ * twistedPsi χ x :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm
    rw [hsplit_univ, h1_inv, one_mul]
    field_simp [hphi_ne]
    ring
  have hnorm_lhs :
      |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ)| =
        ‖(((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ))‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bound :
      ‖(twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (r : ZMod q)⁻¹ * twistedPsi χ x‖ ≤
        (q.totient : ℝ) * ((K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32)) := by
    have htri := norm_add_le
      (twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ))
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        χ (r : ZMod q)⁻¹ * twistedPsi χ x)
    have hsum_er :
        ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (r : ZMod q)⁻¹ * twistedPsi χ x‖ ≤
          ((q.totient : ℝ) - 1) * ((K₁ + K₃ + 4) * (N : ℝ) ^ ((17 : ℝ) / 32)) := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm :
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖χ (r : ZMod q)⁻¹ * twistedPsi χ x‖ ≤
            ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              (K₁ + K₃ + 4) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        rw [norm_mul, norm_char_inv_eq_one hr.2 χ, one_mul]
        exact hnonprinc χ (Finset.ne_of_mem_erase hχ)
      refine le_trans hterm ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_er : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card = q.totient - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          card_dirichletChar_eq_totient q]
      rw [hcard_er, Nat.cast_sub (by omega : 1 ≤ q.totient), Nat.cast_one]
    have hK_le1 : (K₁ + K₂ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32) ≤
        (K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have : K₁ + K₂ + 5 ≤ K₁ + K₂ + K₃ + 5 := by linarith
      exact mul_le_mul_of_nonneg_right this hNrpow_nn
    have hK_le2 : (K₁ + K₃ + 4) * (N : ℝ) ^ ((17 : ℝ) / 32) ≤
        (K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have : K₁ + K₃ + 4 ≤ K₁ + K₂ + K₃ + 5 := by linarith
      exact mul_le_mul_of_nonneg_right this hNrpow_nn
    have hphi_sub_nn : 0 ≤ (q.totient : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hphi_pos
      linarith
    have hmul_er : ((q.totient : ℝ) - 1) * ((K₁ + K₃ + 4) * (N : ℝ) ^ ((17 : ℝ) / 32)) ≤
        ((q.totient : ℝ) - 1) * ((K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32)) :=
      mul_le_mul_of_nonneg_left hK_le2 hphi_sub_nn
    linarith
  calc (q.totient : ℝ)⁻¹ *
        ‖(twistedPsi (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (r : ZMod q)⁻¹ * twistedPsi χ x‖
      ≤ (q.totient : ℝ)⁻¹ *
          ((q.totient : ℝ) * ((K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32))) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (K₁ + K₂ + K₃ + 5) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
        rw [← mul_assoc, inv_mul_cancel₀ hphi_pos_r.ne', one_mul]

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
