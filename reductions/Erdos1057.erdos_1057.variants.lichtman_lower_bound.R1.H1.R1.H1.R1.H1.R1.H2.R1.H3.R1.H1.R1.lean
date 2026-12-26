import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1`
(Siegel-Walfisz equidistribution for `U`-rough integers in dyadic intervals `(N, N']`).

We reduce `U`-rough Siegel-Walfisz to two standard inputs:
1. `H1`: Elementary Rankin smooth-number upper bound for integers up to `N'` whose prime
   factors are all at most `V = floor(exp(log x / ((20 * K + 400) * log (log x))))`.
2. `H2`: Standard Siegel-Walfisz theorem for primes in arithmetic progressions:
   `|pi(Y; d, r) - pi(Y) / phi(d)| <= Y / (log Y)^A` for `1 <= d <= (log Y)^B`, `Coprime r d`.

Inside `main`, we partition `b in (N, N']` into three disjoint classes:
- `V`-smooth integers (bounded directly by `H1`),
- integers whose largest prime factor `p > V` satisfies `p^2 | b` (bounded by `N' / V`),
- integers `b = m * p` with simple largest prime factor `p > V`, mapped bijectively to pairs
  `(m, p)` with `1 <= m <= N' / V`, `Coprime m d`, `m` `U`-rough, and prime `p in (L1(m), L2(m)]`
  where `V <= L1(m) <= L2(m) = N' / m` and `d < V` makes `Coprime p d` automatic; applying `H2`
  at `L1(m)` and `L2(m)` and summing `1 / m` gives the uniform bound `N' / (log x)^A`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-- Elementary Rankin smooth-number upper bound for integers in `[1, N']` whose prime factors
are all at most `V = floor(exp(log x / ((20 * K + 400) * log (log x))))`. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K →
    ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / (((20 * K + 400 : ℕ) : ℝ) * Real.log (Real.log x)))⌋₊
      ∀ N' : ℕ, x ^ ((1 : ℝ) / 10) ≤ (N' : ℝ) → (N' : ℝ) ≤ 4 * x →
        (((Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)).card : ℝ) ≤
          (N' : ℝ) / Real.log x ^ K

/-- Standard Siegel-Walfisz theorem for primes in arithmetic progressions:
`|pi(Y; d, r) - pi(Y) / phi(d)| <= Y / (log Y)^A` for `1 <= d <= (log Y)^B`, `Coprime r d`. -/
def H2 : Prop :=
  ∀ A B : ℕ,
    ∀ᶠ Y : ℝ in atTop,
      ∀ (d r : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log Y ^ B → Nat.Coprime r d →
        |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ)| ≤
          Y / Real.log Y ^ A

section Helpers

private lemma abs_sub_le_of_nonneg_le {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ c) (hb : b ≤ c) : |a - b| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_telescoping (V N' : ℕ) (hV : 1 ≤ V) :
    ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ (1 : ℝ) / (V : ℝ) := by
  by_cases hVN : V ≤ N'
  · have hle : ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        ∑ p ∈ Finset.Ioc V N', ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpV : V < p := (Finset.mem_Ioc.mp hp).1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
      have hdiff : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) =
          (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
        field_simp
        linarith
      rw [hdiff]
      have hmul_le : ((p - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (p : ℝ) * (p : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hp0.le
        exact_mod_cast (Nat.sub_le p 1)
      exact one_div_le_one_div_of_le (mul_pos hpm1_pos hp0) hmul_le
    have htel : ∑ p ∈ Finset.Ioc V N', ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
        (1 : ℝ) / (V : ℝ) - (1 : ℝ) / (N' : ℝ) := by
      clear hle
      induction N', hVN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ioc_succ_top hk, ih]
        have : k + 1 - 1 = k := by omega
        rw [this]
        ring
    have hN'nn : (0 : ℝ) ≤ (1 : ℝ) / (N' : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc V N' = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma card_sq_large_prime_le (N' V : ℕ) (hV : 1 ≤ V) :
    (((Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)).card : ℝ) ≤
      (N' : ℝ) / (V : ℝ) := by
  let S := (Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)
  let T := (Finset.Ioc V N').biUnion (fun p => (Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k))
  have hsub : S ⊆ T := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbN⟩, p, hp_pf, hpV, k, hbk⟩ := hb
    have hp_le : p ≤ N' := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_pf)) hbN
    have hpp_pos : 0 < p * p := by nlinarith
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hk_le : k ≤ N' / (p * p) := (Nat.le_div_iff_mul_le hpp_pos).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hpV, hp_le⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hbk.symm⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ Finset.Ioc V N', ((N' / (p * p) : ℕ) : ℝ) := by
    have h1 : S.card ≤ T.card := Finset.card_le_card hsub
    have h2 : T.card ≤ ∑ p ∈ Finset.Ioc V N', ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card :=
      Finset.card_biUnion_le
    have h3 : ∑ p ∈ Finset.Ioc V N', ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card ≤
        ∑ p ∈ Finset.Ioc V N', N' / (p * p) := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      calc ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card
          ≤ (Finset.Icc 1 (N' / (p * p))).card := Finset.card_image_le
        _ = N' / (p * p) := by simp
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  calc (S.card : ℝ)
      ≤ ∑ p ∈ Finset.Ioc V N', ((N' / (p * p) : ℕ) : ℝ) := hcard
    _ ≤ ∑ p ∈ Finset.Ioc V N', (N' : ℝ) / ((p : ℝ) * (p : ℝ)) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        simpa [Nat.cast_mul] using (Nat.cast_div_le (m := N') (n := p * p) (α := ℝ))
    _ = (N' : ℝ) * ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ (N' : ℝ) * ((1 : ℝ) / (V : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_telescoping V N' hV) (Nat.cast_nonneg N')
    _ = (N' : ℝ) / (V : ℝ) := by ring

private lemma harmonic_sum_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this]
        field_simp
        ring
      linarith
    linarith

private lemma exists_coprime_inv_mod {m d r : ℕ} (hd : 1 ≤ d) (hmd : Nat.Coprime m d)
    (hrd : Nat.Coprime r d) :
    ∃ r' : ℕ, Nat.Coprime r' d ∧ ∀ p : ℕ, (m * p ≡ r [MOD d] ↔ p ≡ r' [MOD d]) := by
  have : NeZero d := ⟨by omega⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime m hmd
  let r' : ℕ := ((u⁻¹ : (ZMod d)ˣ) * (r : ZMod d)).val
  have hm_cast : (m : ZMod d) = (u : ZMod d) := (ZMod.coe_unitOfCoprime m hmd).symm
  have hr'_cast : (r' : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * (r : ZMod d) := ZMod.natCast_zmod_val _
  have hmr' : m * r' ≡ r [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hm_cast, hr'_cast, ← mul_assoc, Units.mul_inv, one_mul]
  have hr'd : Nat.Coprime r' d := by
    have hcop_mr' : Nat.Coprime (m * r') d := by
      have : (m * r').gcd d = r.gcd d := Nat.ModEq.gcd_eq hmr'
      exact this.trans hrd
    exact (Nat.coprime_mul_iff_left.mp hcop_mr').2
  refine ⟨r', hr'd, fun p => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [hm_cast, hr'_cast]
  constructor
  · intro h
    calc (p : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (p : ZMod d)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : (ZMod d)ˣ) * (r : ZMod d) := by rw [h]
  · intro h
    calc (u : ZMod d) * (p : ZMod d) = (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) * (r : ZMod d)) := by rw [h]
      _ = (r : ZMod d) := by rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma primeFactors_sup_lt_iff {m p : ℕ} (hp : 0 < p) :
    m.primeFactors.sup id < p ↔ ∀ q ∈ m.primeFactors, q < p := by
  constructor
  · intro h q hq
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hq) h
  · intro h
    exact (Finset.sup_lt_iff hp).mpr (fun q hq => h q hq)

private lemma mem_primeFactors_sup_of_nonempty {b : ℕ} (hb : b.primeFactors.Nonempty) :
    b.primeFactors.sup id ∈ b.primeFactors := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image b.primeFactors id hb
  have heq : b.primeFactors.sup id = q := by
    apply le_antisymm
    · exact Finset.sup_le (fun x hx => hmax x hx)
    · exact Finset.le_sup (f := id) hq
  rw [heq]
  exact hq

private lemma class3_bijection_card {N N' U V d : ℕ} (hV : 1 ≤ V)
    (P : ℕ → Prop) [DecidablePred P]
    (hP_mul : ∀ m p, p.Prime → V < p → (P (m * p) ↔ Nat.Coprime m d ∧ P (m * p))) :
    let P3 (b : ℕ) := (∃ p ∈ b.primeFactors, V < p) ∧ ¬ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
    (((Finset.Ioc N N').filter (fun b => P b ∧ (∀ q ∈ b.primeFactors, U < q) ∧ P3 b)).card : ℝ) =
      ∑ m ∈ (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q),
        let L2 := N' / m
        let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
        (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ P (m * p))).card : ℝ) := by
  intro P3
  let LHS := (Finset.Ioc N N').filter (fun b => P b ∧ (∀ q ∈ b.primeFactors, U < q) ∧ P3 b)
  let Mset := (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q)
  let Pset (m : ℕ) :=
    let L2 := N' / m
    let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
    (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ P (m * p))
  suffices hnat : LHS.card = ∑ m ∈ Mset, (Pset m).card by
    have hcast : (LHS.card : ℝ) = ∑ m ∈ Mset, ((Pset m).card : ℝ) := by
      rw [hnat, Nat.cast_sum]
    exact hcast
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun b _ => ⟨b / b.primeFactors.sup id, b.primeFactors.sup id⟩) ?_ ?_ ?_
  · intro b hb
    simp only [LHS, P3, Finset.mem_filter, Finset.mem_Ioc] at hb
    obtain ⟨⟨hbN, hbN'⟩, hPb, hUb, ⟨p₀, hp₀_pf, hp₀V⟩, hnsq⟩ := hb
    set p := b.primeFactors.sup id
    have hne : b.primeFactors.Nonempty := ⟨p₀, hp₀_pf⟩
    have hp_mem : p ∈ b.primeFactors := mem_primeFactors_sup_of_nonempty hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp_mem).2.2
    have hpV : V < p := lt_of_lt_of_le hp₀V (Finset.le_sup (f := id) hp₀_pf)
    have hpU : U < p := hUb p hp_mem
    set m := b / p
    have hmp : m * p = b := Nat.div_mul_cancel hp_dvd
    have hm_pos : 1 ≤ m := by
      have : 0 < m := Nat.div_pos (Nat.le_of_dvd hb_pos hp_dvd) hp_prime.pos
      omega
    have hm_le : m ≤ N' / V := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < V)).mpr
      calc m * V ≤ m * p := Nat.mul_le_mul_left m hpV.le
        _ = b := hmp
        _ ≤ N' := hbN'
    have hndvd_m : ¬ p ∣ m := by
      intro hpm
      apply hnsq
      obtain ⟨k, hk⟩ := hpm
      exact ⟨k, by rw [← hmp, hk]; ring⟩
    have hm_pf_sub : m.primeFactors ⊆ b.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd (Nat.div_dvd_of_dvd hp_dvd), hb_pos.ne'⟩
    have hmU : ∀ q ∈ m.primeFactors, U < q := fun q hq => hUb q (hm_pf_sub hq)
    have hmsup_lt : m.primeFactors.sup id < p := by
      rw [primeFactors_sup_lt_iff hp_prime.pos]
      intro q hq
      have hq_le : q ≤ p := Finset.le_sup (f := id) (hm_pf_sub hq)
      have hq_ne : q ≠ p := by
        intro hqp
        subst hqp
        exact hndvd_m (Nat.dvd_of_mem_primeFactors hq)
      omega
    have hcop_m : Nat.Coprime m d := ((hP_mul m p hp_prime hpV).mp (by rwa [hmp])).1
    have hp_le_L2 : p ≤ N' / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm, hmp]; exact hbN')
    have hp_gt_Nm : N / m < p := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by rw [mul_comm, hmp]; exact hbN)
    have hp_gt_L1 : min (N' / m) (max U (max V (max (m.primeFactors.sup id) (N / m)))) < p := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      simp only [max_lt_iff]
      exact ⟨hpU, hpV, hmsup_lt, hp_gt_Nm⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hcop_m, hmU⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_L1, hp_le_L2⟩, hp_prime, by rwa [hmp]⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [LHS, P3, Finset.mem_filter] at hb₁ hb₂
    have hp₁ : b₁.primeFactors.sup id ∣ b₁ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_sup_of_nonempty ⟨hb₁.2.2.2.1.choose, hb₁.2.2.2.1.choose_spec.1⟩)
    have hp₂ : b₂.primeFactors.sup id ∣ b₂ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_sup_of_nonempty ⟨hb₂.2.2.2.1.choose, hb₂.2.2.2.1.choose_spec.1⟩)
    have h1 : b₁ / b₁.primeFactors.sup id = b₂ / b₂.primeFactors.sup id := congrArg Sigma.fst heq
    have h2 : b₁.primeFactors.sup id = b₂.primeFactors.sup id := by
      simpa using congrArg Sigma.snd heq
    calc b₁ = (b₁ / b₁.primeFactors.sup id) * b₁.primeFactors.sup id := (Nat.div_mul_cancel hp₁).symm
      _ = (b₂ / b₂.primeFactors.sup id) * b₂.primeFactors.sup id := by rw [h1, h2]
      _ = b₂ := Nat.div_mul_cancel hp₂
  · intro x hx
    rcases x with ⟨m, p⟩
    rw [Finset.mem_sigma] at hx
    obtain ⟨hm_mem, hp_mem⟩ := hx
    simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm_mem
    obtain ⟨⟨hm1, hmle⟩, hcop_m, hmU⟩ := hm_mem
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
    obtain ⟨⟨hpL1, hpL2⟩, hp_prime, hPmp⟩ := hp_mem
    have hmax_lt : max U (max V (max (m.primeFactors.sup id) (N / m))) < p := by
      by_cases hcmp : N' / m ≤ max U (max V (max (m.primeFactors.sup id) (N / m)))
      · rw [min_eq_left hcmp] at hpL1
        omega
      · rw [min_eq_right (le_of_not_ge hcmp)] at hpL1
        exact hpL1
    simp only [max_lt_iff] at hmax_lt
    obtain ⟨hpU, hpV, hmsup_lt, hp_gt_Nm⟩ := hmax_lt
    have hm_pos : 0 < m := by omega
    have hmp_gt_N : N < m * p := by
      have := (Nat.div_lt_iff_lt_mul hm_pos).mp hp_gt_Nm
      rwa [mul_comm]
    have hmp_le_N' : m * p ≤ N' := by
      have := (Nat.le_div_iff_mul_le hm_pos).mp hpL2
      rwa [mul_comm]
    have hpf_eq : (m * p).primeFactors = m.primeFactors ∪ {p} := by
      rw [Nat.primeFactors_mul hm_pos.ne' hp_prime.ne_zero, hp_prime.primeFactors]
    have hsup_eq : (m * p).primeFactors.sup id = p := by
      rw [hpf_eq, Finset.sup_union, Finset.sup_singleton]
      exact max_eq_right (le_of_lt hmsup_lt)
    have hmp_U : ∀ q ∈ (m * p).primeFactors, U < q := by
      intro q hq
      rw [hpf_eq, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with hqm | rfl
      · exact hmU q hqm
      · exact hpU
    have hndvd_m : ¬ p ∣ m := by
      intro hpm
      have hpm_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpm, hm_pos.ne'⟩
      have := (primeFactors_sup_lt_iff hp_prime.pos).mp hmsup_lt p hpm_pf
      omega
    have hnsq : ¬ (p * p ∣ m * p) := by
      intro h
      obtain ⟨k, hk⟩ := h
      apply hndvd_m
      exact ⟨k, Nat.eq_of_mul_eq_mul_right hp_prime.pos (by linarith)⟩
    refine ⟨m * p, ?_, ?_⟩
    · simp only [LHS, P3, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hmp_gt_N, hmp_le_N'⟩, hPmp, hmp_U, ?_, ?_⟩
      · exact ⟨p, by rw [hpf_eq]; simp, hpV⟩
      · rwa [hsup_eq]
    · simp only [hsup_eq, Nat.mul_div_cancel _ hp_prime.pos]

private lemma class3_m_diff_le {L1 L2 d r_m : ℕ} {err : ℝ}
    (h1L1 : 1 ≤ L1) (hL1L2 : L1 ≤ L2)
    (hb1 : |(((Finset.Icc 1 L1).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L1).filter Nat.Prime).card : ℝ)| ≤ err)
    (hb2 : |(((Finset.Icc 1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L2).filter Nat.Prime).card : ℝ)| ≤ err) :
    |(((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Ioc L1 L2).filter Nat.Prime).card : ℝ)| ≤ 2 * err := by
  have hsplit : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (((Finset.Ioc L1 L2).filter Q).card : ℝ) =
        (((Finset.Icc 1 L2).filter Q).card : ℝ) - (((Finset.Icc 1 L1).filter Q).card : ℝ) := by
    intro Q _
    have hunion : (Finset.Icc 1 L2).filter Q = (Finset.Icc 1 L1).filter Q ∪ (Finset.Ioc L1 L2).filter Q := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hQ⟩
        by_cases hle : n ≤ L1
        · exact Or.inl ⟨⟨h1, hle⟩, hQ⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hQ⟩
      · rintro (⟨⟨h1, h2⟩, hQ⟩ | ⟨⟨h1, h2⟩, hQ⟩)
        · exact ⟨⟨h1, by omega⟩, hQ⟩
        · exact ⟨⟨by omega, h2⟩, hQ⟩
    have hdisj : Disjoint ((Finset.Icc 1 L1).filter Q) ((Finset.Ioc L1 L2).filter Q) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    have hcard : ((Finset.Icc 1 L2).filter Q).card =
        ((Finset.Icc 1 L1).filter Q).card + ((Finset.Ioc L1 L2).filter Q).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcast : (((Finset.Icc 1 L2).filter Q).card : ℝ) =
        (((Finset.Icc 1 L1).filter Q).card : ℝ) + (((Finset.Ioc L1 L2).filter Q).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hsplit (fun p => p.Prime ∧ p ≡ r_m [MOD d]), hsplit Nat.Prime]
  set A2 := (((Finset.Icc 1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ)
  set A1 := (((Finset.Icc 1 L1).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ)
  set B2 := (((Finset.Icc 1 L2).filter Nat.Prime).card : ℝ)
  set B1 := (((Finset.Icc 1 L1).filter Nat.Prime).card : ℝ)
  set φ := (1 : ℝ) / (Nat.totient d : ℝ)
  have heq : (A2 - A1) - φ * (B2 - B1) = (A2 - φ * B2) - (A1 - φ * B1) := by ring
  rw [heq]
  calc |(A2 - φ * B2) - (A1 - φ * B1)|
      ≤ |A2 - φ * B2| + |A1 - φ * B1| := abs_sub _ _
    _ ≤ err + err := add_le_add hb2 hb1
    _ = 2 * err := by ring

private lemma rpow_half_le_exp_bound (C_K : ℕ) (hCK : 1 ≤ C_K) :
    ∀ᶠ x : ℝ in atTop,
      2 * (C_K : ℝ) * Real.log (Real.log x) ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
  have hev_u : ∀ᶠ u : ℝ in atTop, 2 * (C_K : ℝ) * Real.log u ≤ u ^ ((1 : ℝ) / 2) := by
    have hbound := hlo.bound (show (0 : ℝ) < 1 / (2 * (C_K : ℝ)) by positivity)
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with u hu hu1
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
    have hCK_pos : (0 : ℝ) < 2 * (C_K : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hu hCK_pos.le
    have hsimp : 2 * (C_K : ℝ) * (1 / (2 * (C_K : ℝ)) * u ^ ((1 : ℝ) / 2)) = u ^ ((1 : ℝ) / 2) := by
      field_simp
    linarith
  exact Real.tendsto_log_atTop.eventually hev_u

private lemma pow_le_exp_rpow_half (M : ℕ) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ M ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := by
  have hlo : (fun t : ℝ => t ^ (2 * M)) =o[atTop] Real.exp := isLittleO_pow_exp_atTop
  have hev_t : ∀ᶠ t : ℝ in atTop, max c 1 * t ^ (2 * M) ≤ Real.exp t := by
    have hcpos : 0 < max c 1 := lt_of_lt_of_le (by norm_num) (le_max_right c 1)
    have hbound := hlo.bound (show (0 : ℝ) < 1 / max c 1 by positivity)
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_of_nonneg (pow_nonneg ht0 _), Real.norm_of_nonneg (Real.exp_pos t).le] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hcpos.le
    have hsimp : max c 1 * (1 / max c 1 * Real.exp t) = Real.exp t := by field_simp
    linarith
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [htend.eventually hev_t, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog1
  have hsq : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ (2 * M) = (Real.log x) ^ M := by
    rw [pow_mul]
    have h2 : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log x)]
      norm_num
    rw [h2]
  rw [hsq] at hx
  have hc_le : c * (Real.log x) ^ M ≤ max c 1 * (Real.log x) ^ M :=
    mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg (by linarith) _)
  exact le_trans hc_le hx

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 A B
  set K : ℕ := A + 2
  set C_K : ℕ := 20 * K + 400
  set A' : ℕ := 2 * (A + 4)
  set B' : ℕ := 2 * B
  have hK1 : 1 ≤ K := by omega
  have hCK1 : 1 ≤ C_K := by omega
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (h2 A' B')
  have hev_V_log : ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
      Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) ≤ (V : ℝ) := by
    have htend : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    filter_upwards [rpow_half_le_exp_bound C_K hCK1,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      htend.eventually (eventually_ge_atTop (1 : ℝ))] with x hbound hloge ht1
    dsimp only
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hloge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hloge
      rw [Real.log_exp] at this
      linarith
    have hden_pos : 0 < (C_K : ℝ) * Real.log (Real.log x) := by positivity
    have hdiv_ge : 2 * (Real.log x) ^ ((1 : ℝ) / 2) ≤
        Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
      rw [le_div_iff₀ hden_pos]
      have hsq : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
        rw [← Real.rpow_add hlog_pos]
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 2))
      linarith only [hmul, hsq]
    have hexp_ge : Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) ≤
        Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Real.exp_le_exp.mpr hdiv_ge
    set E := Real.exp ((Real.log x) ^ ((1 : ℝ) / 2))
    have hE2 : 2 ≤ E := by
      have : Real.exp 1 ≤ E := Real.exp_le_exp.mpr ht1
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hE2_le : E + 1 ≤ Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) := by
      have hsq : Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) = E * E := by
        dsimp [E]; rw [← Real.exp_add]; ring_nf
      rw [hsq]
      nlinarith
    have hfl := Nat.lt_floor_add_one (Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))))
    linarith
  have hev_V_le_x10 : ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
      (V : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have hev_ll : ∀ᶠ x : ℝ in atTop, (10 : ℝ) ≤ (C_K : ℝ) * Real.log (Real.log x) := by
      have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      filter_upwards [htend.eventually (eventually_ge_atTop (10 : ℝ))] with x hx
      have hCK1r : (1 : ℝ) ≤ (C_K : ℝ) := by exact_mod_cast hCK1
      nlinarith
    filter_upwards [hev_ll, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    dsimp only
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hdiv_le : Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) ≤ Real.log x / 10 :=
      div_le_div_of_nonneg_left hlog_pos.le (by norm_num) hx
    calc (⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊ : ℝ)
        ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (Real.log x / 10) := Real.exp_le_exp.mpr hdiv_le
      _ = x ^ ((1 : ℝ) / 10) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
          ring_nf
  have hev_V_Y0 : ∀ᶠ x : ℝ in atTop,
      max Y₀ 16 ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := by
    have htend : Tendsto (fun x : ℝ => Real.exp ((Real.log x) ^ ((1 : ℝ) / 2))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop)
    exact htend.eventually (eventually_ge_atTop (max Y₀ 16))
  have hev_log_big : ∀ᶠ x : ℝ in atTop,
      16 * (1 + Real.log (4 * x)) ≤ (Real.log x) ^ 4 ∧ 8 ≤ (Real.log x) ^ 2 ∧ 2 ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 : ℝ)),
      eventually_gt_atTop (1 : ℝ)] with x hlog hx1
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; ring
      rw [this]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    have hlog4x : Real.log (4 * x) = Real.log 4 + Real.log x :=
      Real.log_mul (by norm_num) (by linarith)
    refine ⟨?_, ?_, by linarith⟩
    · rw [hlog4x]
      nlinarith [sq_nonneg (Real.log x - 16), sq_nonneg (Real.log x)]
    · nlinarith
  filter_upwards [h1 K hK1, hev_V_log, hev_V_le_x10, hev_V_Y0, hev_log_big,
    pow_le_exp_rpow_half B 2, pow_le_exp_rpow_half A 8,
    eventually_ge_atTop (1 : ℝ)] with x hx1 hVlog hVx10 hVY0 hlogbig hpowB hpowA hx_ge1
  set V : ℕ := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
  have hV_real : Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) ≤ (V : ℝ) := hVlog
  have hV16 : (16 : ℝ) ≤ (V : ℝ) := le_trans (le_trans (le_max_right Y₀ 16) hVY0) hV_real
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ (V : ℝ) := by linarith
    exact_mod_cast this
  have hV_Y0 : Y₀ ≤ (V : ℝ) := le_trans (le_trans (le_max_left Y₀ 16) hVY0) hV_real
  have hlogx_ge2 : 2 ≤ Real.log x := hlogbig.2.2
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogV_ge : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (V : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hV_real
    rwa [Real.log_exp] at this
  have hlogV_pos : 0 < Real.log (V : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogx_pos _) hlogV_ge
  intro N N' U d r hN_lo hNN' _hN'4N hN'_hi _hU_hi hd1 hd_le hrd
  have hV_le_N' : (V : ℝ) ≤ (N' : ℝ) :=
    le_trans hVx10 (le_trans hN_lo (by exact_mod_cast hNN'))
  have hd_lt_V : d < V := by
    have hd_lt_r : (d : ℝ) < (V : ℝ) := by
      have hpos : 0 < (Real.log x) ^ B := pow_pos hlogx_pos B
      linarith
    exact_mod_cast hd_lt_r
  let P1 (b : ℕ) : Prop := ∀ p ∈ b.primeFactors, p ≤ V
  let P2 (b : ℕ) : Prop := (∃ p ∈ b.primeFactors, V < p) ∧ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
  let P3 (b : ℕ) : Prop := (∃ p ∈ b.primeFactors, V < p) ∧ ¬ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
  let diff_on (Q : ℕ → Prop) [DecidablePred Q] : ℝ :=
    (∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ Q b), (1 : ℝ)) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) *
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ Q b), (1 : ℝ))
  have hsplit_sum : ∀ (R : ℕ → Prop) [DecidablePred R],
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) =
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ)) +
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ)) +
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b), (1 : ℝ)) := by
    intro R _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdisj12 : Disjoint
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b))
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)) := by
      rw [Finset.disjoint_left]
      intro b h1b h2b
      simp only [Finset.mem_filter, P1, P2] at h1b h2b
      obtain ⟨p, hp, hpV⟩ := h2b.2.2.2.1
      have := h1b.2.2.2 p hp
      omega
    have hdisj12_3 : Disjoint
        (((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)) ∪
         ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)))
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b)) := by
      rw [Finset.disjoint_left]
      intro b h12 h3b
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3] at h12 h3b
      rcases h12 with h1b | h2b
      · obtain ⟨p, hp, hpV⟩ := h3b.2.2.2.1
        have := h1b.2.2.2 p hp
        omega
      · exact h3b.2.2.2.2 h2b.2.2.2.2
    have hunion : (Finset.Ioc N N').filter (fun b => R b ∧ ∀ p ∈ b.primeFactors, U < p) =
        (((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)) ∪
         ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b))) ∪
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b)) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3]
      constructor
      · rintro ⟨hbI, hRb, hUb⟩
        by_cases h1b : ∀ p ∈ b.primeFactors, p ≤ V
        · exact Or.inl (Or.inl ⟨hbI, hRb, hUb, h1b⟩)
        · have hex : ∃ p ∈ b.primeFactors, V < p := by
            by_contra hno
            apply h1b
            intro p hp
            by_contra hgt
            exact hno ⟨p, hp, by omega⟩
          by_cases hsq : b.primeFactors.sup id * b.primeFactors.sup id ∣ b
          · exact Or.inl (Or.inr ⟨hbI, hRb, hUb, hex, hsq⟩)
          · exact Or.inr ⟨hbI, hRb, hUb, hex, hsq⟩
      · rintro ((⟨hbI, hRb, hUb, _⟩ | ⟨hbI, hRb, hUb, _⟩) | ⟨hbI, hRb, hUb, _⟩) <;> exact ⟨hbI, hRb, hUb⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
    push_cast
    ring
  have htotal_eq :
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) =
      diff_on P1 + diff_on P2 + diff_on P3 := by
    rw [hsplit_sum (fun b => b ≡ r [MOD d]), hsplit_sum (fun b => Nat.Coprime b d)]
    dsimp only [diff_on]
    ring
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hinv_phi_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
  have hdiff1 : |diff_on P1| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    have hsub : ∀ (R : ℕ → Prop) [DecidablePred R],
        (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b) ⊆
        (Finset.Icc 1 N').filter P1 := by
      intro R _ b hb
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨by omega, hb.1.2⟩, hb.2.2.2⟩
    have hcard_le : (((Finset.Icc 1 N').filter P1).card : ℝ) ≤ (N' : ℝ) / Real.log x ^ K :=
      hx1 N' (le_trans hN_lo (by exact_mod_cast hNN')) hN'_hi
    have h1a : ∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ) ≤
        (N' : ℝ) / Real.log x ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact le_trans (by exact_mod_cast Finset.card_le_card (hsub _)) hcard_le
    have h1b : ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ)) ≤
        (N' : ℝ) / Real.log x ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)).card : ℝ)
          ≤ 1 * (((Finset.Icc 1 N').filter P1).card : ℝ) :=
            mul_le_mul hinv_phi_le1 (by exact_mod_cast Finset.card_le_card (hsub _)) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (N' : ℝ) / Real.log x ^ K := by linarith
    have hK_le : (N' : ℝ) / Real.log x ^ K ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
      have hpowK : Real.log x ^ K = Real.log x ^ A * Real.log x ^ 2 := by
        dsimp [K]; rw [pow_add]
      rw [hpowK]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N') (by positivity)
      have : 4 ≤ Real.log x ^ 2 := by linarith [hlogbig.2.1]
      nlinarith [pow_pos hlogx_pos A]
    exact le_trans (abs_sub_le_of_nonneg_le (Finset.sum_nonneg (fun _ _ => by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) h1a h1b) hK_le
  have hdiff2 : |diff_on P2| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    let S2 := (Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)
    have hsub : ∀ (R : ℕ → Prop) [DecidablePred R],
        (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b) ⊆ S2 := by
      intro R _ b hb
      simp only [S2, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, P2] at hb ⊢
      obtain ⟨⟨hbN, hbN'⟩, _, _, ⟨p₀, hp₀_pf, hp₀V⟩, hsq⟩ := hb
      refine ⟨⟨by omega, hbN'⟩, b.primeFactors.sup id, mem_primeFactors_sup_of_nonempty ⟨p₀, hp₀_pf⟩,
        lt_of_lt_of_le hp₀V (Finset.le_sup (f := id) hp₀_pf), hsq⟩
    have hcard_le : (S2.card : ℝ) ≤ (N' : ℝ) / (V : ℝ) := card_sq_large_prime_le N' V hV1
    have h2a : ∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ) ≤
        (N' : ℝ) / (V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact le_trans (by exact_mod_cast Finset.card_le_card (hsub _)) hcard_le
    have h2b : ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ)) ≤
        (N' : ℝ) / (V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)).card : ℝ)
          ≤ 1 * (S2.card : ℝ) :=
            mul_le_mul hinv_phi_le1 (by exact_mod_cast Finset.card_le_card (hsub _)) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (N' : ℝ) / (V : ℝ) := by linarith
    have hV_le : (N' : ℝ) / (V : ℝ) ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N') (by positivity)
      have : 4 * Real.log x ^ A ≤ 8 * Real.log x ^ A := by linarith [pow_pos hlogx_pos A]
      linarith [hpowA, hV_real]
    exact le_trans (abs_sub_le_of_nonneg_le (Finset.sum_nonneg (fun _ _ => by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) h2a h2b) hV_le
  have hdiff3 : |diff_on P3| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    let Mset := (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q)
    have hP_mod : ∀ m p, p.Prime → V < p → (m * p ≡ r [MOD d] ↔ Nat.Coprime m d ∧ m * p ≡ r [MOD d]) := by
      intro m p _ _
      constructor
      · intro hmod
        have hcop_mp : Nat.Coprime (m * p) d := by
          have : (m * p).gcd d = r.gcd d := Nat.ModEq.gcd_eq hmod
          exact this.trans hrd
        exact ⟨(Nat.coprime_mul_iff_left.mp hcop_mp).1, hmod⟩
      · exact And.right
    have hP_cop : ∀ m p, p.Prime → V < p → (Nat.Coprime (m * p) d ↔ Nat.Coprime m d ∧ Nat.Coprime (m * p) d) := by
      intro m p _ _
      constructor
      · intro hcop; exact ⟨(Nat.coprime_mul_iff_left.mp hcop).1, hcop⟩
      · exact And.right
    have hbij1 := class3_bijection_card (N := N) (N' := N') (U := U) (V := V) (d := d) hV1
      (fun b => b ≡ r [MOD d]) hP_mod
    have hbij2 := class3_bijection_card (N := N) (N' := N') (U := U) (V := V) (d := d) hV1
      (fun b => Nat.Coprime b d) hP_cop
    have hdiff3_eq : diff_on P3 =
        ∑ m ∈ Mset,
          let L2 := N' / m
          let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
          ((((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d])).card : ℝ) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d)).card : ℝ)) := by
      dsimp only [diff_on]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hbij1, hbij2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff3_eq]
    have hterm_bound : ∀ m ∈ Mset,
        let L2 := N' / m
        let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
        |(((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d])).card : ℝ) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d)).card : ℝ)| ≤
          2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by
      intro m hm
      dsimp only
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmle⟩, hcop_m, _⟩ := hm
      set L2 := N' / m
      set L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
      have hV_le_L2 : V ≤ L2 := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
        calc V * m = m * V := Nat.mul_comm V m
          _ ≤ (N' / V) * V := Nat.mul_le_mul_right V hmle
          _ ≤ N' := Nat.div_mul_le_self N' V
      have hV_le_L1 : V ≤ L1 := le_min hV_le_L2 (le_trans (le_max_left _ _) (le_max_right _ _))
      have hL1_le_L2 : L1 ≤ L2 := min_le_left _ _
      obtain ⟨r_m, hr_m_cop, hr_m_iff⟩ := exists_coprime_inv_mod hd1 hcop_m hrd
      have hfilt1 : (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d]) =
          (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d]) := by
        refine Finset.filter_congr (fun p _ => ?_)
        exact and_congr_right (fun _ => hr_m_iff p)
      have hfilt2 : (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d) =
          (Finset.Ioc L1 L2).filter Nat.Prime := by
        refine Finset.filter_congr (fun p hp => ?_)
        have hpV : V < p := lt_of_le_of_lt hV_le_L1 (Finset.mem_Ioc.mp hp).1
        constructor
        · exact And.left
        · intro hp_prime
          refine ⟨hp_prime, Nat.coprime_mul_iff_left.mpr ⟨hcop_m, ?_⟩⟩
          rw [hp_prime.coprime_iff_not_dvd]
          intro hpd
          have : p ≤ d := Nat.le_of_dvd (by omega) hpd
          omega
      rw [hfilt1, hfilt2]
      have hSW_at : ∀ L : ℕ, V ≤ L → L ≤ L2 →
          |(((Finset.Icc 1 L).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L).filter Nat.Prime).card : ℝ)| ≤
            ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by
        intro L hVL hLL2
        have hLY0 : Y₀ ≤ (L : ℝ) := le_trans hV_Y0 (by exact_mod_cast hVL)
        have hlogL_ge : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (L : ℝ) :=
          le_trans hlogV_ge (Real.log_le_log (by exact_mod_cast (by omega : 0 < V)) (by exact_mod_cast hVL))
        have hlog_sq : Real.log x ≤ (Real.log (L : ℝ)) ^ 2 := by
          have h1 : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
          rw [← h1]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hlogx_pos.le _) hlogL_ge 2
        have hd_le_L : (d : ℝ) ≤ (Real.log (L : ℝ)) ^ B' := by
          calc (d : ℝ) ≤ (Real.log x) ^ B := hd_le
            _ ≤ ((Real.log (L : ℝ)) ^ 2) ^ B := pow_le_pow_left₀ hlogx_pos.le hlog_sq B
            _ = (Real.log (L : ℝ)) ^ B' := by dsimp [B']; rw [← pow_mul]
        have hsw := hY₀ (L : ℝ) hLY0 d r_m hd1 hd_le_L hr_m_cop
        rw [Nat.floor_natCast] at hsw
        have hpow_le : (Real.log x) ^ (A + 4) ≤ (Real.log (L : ℝ)) ^ A' := by
          calc (Real.log x) ^ (A + 4) ≤ ((Real.log (L : ℝ)) ^ 2) ^ (A + 4) :=
                pow_le_pow_left₀ hlogx_pos.le hlog_sq (A + 4)
            _ = (Real.log (L : ℝ)) ^ A' := by dsimp [A']; rw [← pow_mul]
        have hL_le : (L : ℝ) ≤ (N' : ℝ) / (m : ℝ) :=
          le_trans (by exact_mod_cast hLL2) (Nat.cast_div_le (m := N') (n := m) (α := ℝ))
        calc |(((Finset.Icc 1 L).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
              ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L).filter Nat.Prime).card : ℝ)|
            ≤ (L : ℝ) / (Real.log (L : ℝ)) ^ A' := hsw
          _ ≤ ((N' : ℝ) / (m : ℝ)) / (Real.log x) ^ (A + 4) := by
              exact div_le_div₀ (by positivity) hL_le (pow_pos hlogx_pos _) hpow_le
      have hres := class3_m_diff_le (le_trans hV1 hV_le_L1) hL1_le_L2
        (hSW_at L1 hV_le_L1 hL1_le_L2) (hSW_at L2 hV_le_L2 le_rfl)
      have heq : 2 * ((N' : ℝ) / (m : ℝ) / Real.log x ^ (A + 4)) =
          2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by ring
      linarith only [hres, heq]
    have hMset_sub : Mset ⊆ Finset.Icc 1 (N' / V) := Finset.filter_subset _ _
    have hharm : ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (4 * x) := by
      have hNV1 : 1 ≤ N' / V := by
        have hVN' : V ≤ N' := by exact_mod_cast hV_le_N'
        exact Nat.div_pos hVN' (by omega)
      calc ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ)
          ≤ 1 + Real.log ((N' / V : ℕ) : ℝ) := harmonic_sum_le (N' / V) hNV1
        _ ≤ 1 + Real.log (4 * x) := by
            have hle1 : ((N' / V : ℕ) : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.div_le_self N' V
            have hpos1 : (0 : ℝ) < ((N' / V : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N' / V)
            linarith [Real.log_le_log hpos1 (le_trans hle1 hN'_hi)]
    calc |∑ m ∈ Mset, _|
        ≤ ∑ m ∈ Mset, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Mset, (2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4)) :=
          Finset.sum_le_sum (fun m hm => hterm_bound m hm)
      _ ≤ ∑ m ∈ Finset.Icc 1 (N' / V), (2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hMset_sub (fun _ _ _ => by positivity)
      _ = (2 * (N' : ℝ) / Real.log x ^ (A + 4)) * ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      _ ≤ (2 * (N' : ℝ) / Real.log x ^ (A + 4)) * (1 + Real.log (4 * x)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
          have hpow : Real.log x ^ (A + 4) = Real.log x ^ A * Real.log x ^ 4 := pow_add _ _ _
          rw [hpow]
          have h4pos : 0 < 4 * Real.log x ^ A := by positivity
          have hA4pos : 0 < Real.log x ^ A * Real.log x ^ 4 := by positivity
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hA4pos h4pos]
          have h16 : 8 * (1 + Real.log (4 * x)) ≤ Real.log x ^ 4 := by
            have h1 := hlogbig.1
            have h2 : 0 ≤ 1 + Real.log (4 * x) := by
              have : 1 ≤ 4 * x := by linarith
              linarith [Real.log_nonneg this]
            linarith only [h1, h2]
          have hN'nn : 0 ≤ (N' : ℝ) := Nat.cast_nonneg N'
          have hAp : 0 ≤ Real.log x ^ A := (pow_pos hlogx_pos A).le
          have hstep1 : 8 * (1 + Real.log (4 * x)) * ((N' : ℝ) * Real.log x ^ A) ≤
              Real.log x ^ 4 * ((N' : ℝ) * Real.log x ^ A) :=
            mul_le_mul_of_nonneg_right h16 (mul_nonneg hN'nn hAp)
          linarith only [hstep1]
  rw [htotal_eq]
  have htri : |diff_on P1 + diff_on P2 + diff_on P3| ≤ |diff_on P1| + |diff_on P2| + |diff_on P3| := by
    linarith only [abs_add_le (diff_on P1 + diff_on P2) (diff_on P3), abs_add_le (diff_on P1) (diff_on P2)]
  have hsum_le : (N' : ℝ) / (4 * Real.log x ^ A) + (N' : ℝ) / (4 * Real.log x ^ A) +
      (N' : ℝ) / (4 * Real.log x ^ A) ≤ (N' : ℝ) / Real.log x ^ A := by
    have hnn : 0 ≤ (N' : ℝ) / Real.log x ^ A := by positivity
    have heq : (N' : ℝ) / (4 * Real.log x ^ A) = (1 / 4 : ℝ) * ((N' : ℝ) / Real.log x ^ A) := by ring
    rw [heq]
    linarith
  linarith

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
