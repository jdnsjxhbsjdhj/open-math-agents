import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- Credit: @bigdegenenergy

/-!
Stratify Deuring's ordinary trace-count formula
`OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1.H2` by `j`-invariant over finite
fields `K` of cardinality `q = p ^ (m + 1)` (`p >= 5`) at ordinary traces `t` (`t^2 <= 4*q`,
`p ∤ t`):

1. `H1`: Exact count of `j = 1728` curves `y^2 = x^3 + A*x` (`A != 0`) with trace `t`.
2. `H2`: Exact count of `j = 0` curves `y^2 = x^3 + B` (`B != 0`) with trace `t`.
3. `H3`: Exact count of generic `j in K \ {0, 1728}` whose canonical curve
   `y^2 = x^3 + 3*j*(1728 - j)*x + 2*j*(1728 - j)^2` has trace `±t`, equated to the integer count
   of reduced positive definite binary quadratic forms `(a, b, c)` of discriminant `-(4*q - t^2)`
   excluding `(a, 0, a)` and `(a, a, a)`.

Inside `main`, we partition smooth short Weierstrass models `(A, B)` into `B = 0`, `A = 0`, and
`A != 0 ∧ B != 0`; construct the explicit bijection between `A != 0 ∧ B != 0` and
`(K \ {0, 1728}) × Kˣ`; prove the quadratic-twist trace sign flip and square/non-square half-split
for `t != 0`; and decompose the Hurwitz class number into its `1/2`, `1/3`, and generic integer
contributions.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Classical

section Helpers

private lemma charP_of_card {K : Type} [Field K] [Fintype K] {p m : ℕ} (hp : Nat.Prime p)
    (hcard : Fintype.card K = p ^ (m + 1)) : CharP K p := by
  obtain ⟨n, _, hn⟩ := FiniteField.card K (ringChar K)
  have hprime : Nat.Prime (ringChar K) := CharP.char_is_prime K (ringChar K)
  have hdvd : ringChar K ∣ p ^ (m + 1) := by
    rw [← hcard, hn]
    exact dvd_pow_self _ n.pos.ne'
  have hrc : ringChar K = p :=
    (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
  rw [← hrc]
  exact ringChar.charP K

private lemma natCast_ne_zero_of_lt {K : Type} [Field K] {p : ℕ} [CharP K p]
    {n : ℕ} (hn0 : 0 < n) (hnp : n < p) : (n : K) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (CharP.cast_eq_zero_iff K p n).mp h
  have := Nat.le_of_dvd hn0 hdvd
  omega

private lemma two_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (2 : K) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (K := K) (p := p) (n := 2) (by omega) (by omega)

private lemma three_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (3 : K) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (K := K) (p := p) (n := 3) (by omega) (by omega)

private lemma four_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have h4 : (4 : K) = (2 : K) * (2 : K) := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma twentyseven_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (27 : K) ≠ 0 := by
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_charP hp5
  have h27 : (27 : K) = (3 : K) ^ 3 := by norm_num
  rw [h27]
  exact pow_ne_zero 3 h3

private lemma c1728_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (1728 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_charP hp5
  have h1728 : (1728 : K) = (2 : K) ^ 6 * (3 : K) ^ 3 := by norm_num
  rw [h1728]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

private def affinePts {K : Type} [Field K] [Fintype K] [DecidableEq K] (A B : K) : ℕ :=
  ((Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card

private def wTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (A B : K) : ℤ :=
  (Fintype.card K : ℤ) - (affinePts A B : ℤ)

private lemma sq_sol_count_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = 0)).card = 1 := by
  have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = 0) = {0} := by
    ext y
    simp
  rw [h, Finset.card_singleton]

private lemma sq_sol_count_isSquare {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) (hsq : IsSquare c) :
    ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c)).card = 2 := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : r ≠ 0 := by
    intro h0
    apply hc
    simp [h0]
  have hrne : r ≠ -r := by
    intro heq
    have : (2 : K) * r = 0 := by linear_combination heq
    exact mul_ne_zero h2 hr this
  have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = r * r) = {r, -r} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      have : (y - r) * (y + r) = 0 := by linear_combination hy
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    · rintro (rfl | rfl) <;> ring
  rw [h, Finset.card_pair hrne]

private lemma sq_sol_count_not_isSquare {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {c : K} (hnsq : ¬ IsSquare c) :
    ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy
  exact hnsq ⟨y, by rw [← sq, hy]⟩

private lemma isSquare_mul_iff_of_not_isSquare {K : Type} [Field K] [Fintype K]
    {v c : K} (hv : v ≠ 0) (hc : c ≠ 0) (hnv : ¬ IsSquare v) :
    IsSquare (v * c) ↔ ¬ IsSquare c := by
  constructor
  · intro hvc hsc
    obtain ⟨a, ha⟩ := hvc
    obtain ⟨b, hb⟩ := hsc
    have hb0 : b ≠ 0 := by
      intro h0
      apply hc
      simp [hb, h0]
    apply hnv
    refine ⟨a / b, ?_⟩
    have hmul : v * (b * b) = a * a := by rw [← hb, ha]
    field_simp [hb0]
    linear_combination hmul
  · intro hnc
    by_contra hnvc
    have hmul_sq : IsSquare (v * c) ∨ IsSquare v ∨ IsSquare c := by
      have hsq_u : ∀ x : Kˣ, IsSquare (x : K) ↔ IsSquare x := by
        intro x
        constructor
        · rintro ⟨a, ha⟩
          have ha0 : a ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at ha
            exact x.ne_zero ha
          refine ⟨Units.mk0 a ha0, ?_⟩
          ext
          exact ha
        · rintro ⟨u, hu⟩
          refine ⟨(u : K), ?_⟩
          simpa using congrArg Units.val hu
      set uv : Kˣ := Units.mk0 v hv
      set uc : Kˣ := Units.mk0 c hc
      have hnv' : ¬ IsSquare uv := fun h => hnv ((hsq_u uv).mpr h)
      have hnc' : ¬ IsSquare uc := fun h => hnc ((hsq_u uc).mpr h)
      have hcyc : IsCyclic Kˣ := inferInstance
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨kv, hkv⟩ := hg uv
      obtain ⟨kc, hkc⟩ := hg uc
      change g ^ kv = uv at hkv
      change g ^ kc = uc at hkc
      have hkv_odd : ¬ Even kv := by
        intro ⟨m, hm⟩
        apply hnv'
        refine ⟨g ^ m, ?_⟩
        rw [← zpow_add, ← hm, hkv]
      have hkc_odd : ¬ Even kc := by
        intro ⟨m, hm⟩
        apply hnc'
        refine ⟨g ^ m, ?_⟩
        rw [← zpow_add, ← hm, hkc]
      have hsum_even : Even (kv + kc) := by
        rw [Int.even_iff] at hkv_odd hkc_odd ⊢
        omega
      obtain ⟨m, hm⟩ := hsum_even
      left
      refine ⟨(g ^ m : Kˣ), ?_⟩
      have hprod : uv * uc = g ^ m * g ^ m := by
        rw [← zpow_add, ← hm, zpow_add, hkv, hkc]
      have := congrArg Units.val hprod
      simpa [uv, uc] using this
    rcases hmul_sq with h | h | h
    · exact hnvc h
    · exact hnv h
    · exact hnc h

private lemma affinePts_eq_sum {K : Type} [Field K] [Fintype K] [DecidableEq K] (A B : K) :
    affinePts A B =
      ∑ x : K, ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x + B)).card := by
  unfold affinePts
  have h : (Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B) =
      (Finset.univ : Finset K).biUnion (fun x =>
        ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x + B)).map
          ⟨fun y => (x, y), fun y1 y2 h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨x, y, h, rfl⟩
    · rintro ⟨x', y', h, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h
  rw [h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map]
  · intro x1 _ x2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨y1, _, rfl⟩ := hp1
    obtain ⟨y2, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).1.symm

private lemma affinePts_scale_sq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (A B : K) {v : K} (hv : v ≠ 0) (hsq : IsSquare v) :
    affinePts (v ^ 2 * A) (v ^ 3 * B) = affinePts A B := by
  obtain ⟨u, rfl⟩ := hsq
  have hu : u ≠ 0 := by
    intro h0
    apply hv
    simp [h0]
  unfold affinePts
  refine Finset.card_bij (fun xy _ => (xy.1 / u ^ 2, xy.2 / u ^ 3)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    field_simp [hu]
    linear_combination hxy
  · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
    have hx := (Prod.mk.inj heq).1
    have hy := (Prod.mk.inj heq).2
    have hx' : x1 = x2 := by
      have := congrArg (fun z => z * u ^ 2) hx
      simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hu)] using this
    have hy' : y1 = y2 := by
      have := congrArg (fun z => z * u ^ 3) hy
      simpa [div_mul_cancel₀ _ (pow_ne_zero 3 hu)] using this
    exact Prod.ext hx' hy'
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    refine ⟨(u ^ 2 * x, u ^ 3 * y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linear_combination u ^ 6 * hxy
    · ext <;> field_simp [hu]

private lemma wTrace_scale_sq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (A B : K) {v : K} (hv : v ≠ 0) (hsq : IsSquare v) :
    wTrace (v ^ 2 * A) (v ^ 3 * B) = wTrace A B := by
  unfold wTrace
  rw [affinePts_scale_sq A B hv hsq]

private lemma affinePts_scale_not_sq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (A B : K) {v : K} (hv : v ≠ 0) (hnsq : ¬ IsSquare v) :
    affinePts A B + affinePts (v ^ 2 * A) (v ^ 3 * B) = 2 * Fintype.card K := by
  rw [affinePts_eq_sum A B, affinePts_eq_sum (v ^ 2 * A) (v ^ 3 * B)]
  have hreindex :
      (∑ x' : K, ((Finset.univ : Finset K).filter
          (fun y : K => y ^ 2 = x' ^ 3 + (v ^ 2 * A) * x' + v ^ 3 * B)).card) =
        ∑ x : K, ((Finset.univ : Finset K).filter
          (fun y : K => y ^ 2 = v ^ 3 * (x ^ 3 + A * x + B))).card := by
    refine (Fintype.sum_equiv (Equiv.mulLeft₀ v hv) _ _ fun x => ?_).symm
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.mulLeft₀_apply]
    constructor <;> intro h <;> linear_combination h
  rw [hreindex, ← Finset.sum_add_distrib]
  have hterm : ∀ x : K,
      ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x + B)).card +
      ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = v ^ 3 * (x ^ 3 + A * x + B))).card = 2 := by
    intro x
    set c : K := x ^ 3 + A * x + B
    by_cases hc : c = 0
    · simp only [hc, mul_zero, sq_sol_count_zero]
    · have hv3_ne : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
      have hv3_nsq : ¬ IsSquare (v ^ 3) := by
        intro ⟨r, hr⟩
        apply hnsq
        refine ⟨r / v, ?_⟩
        field_simp [hv]
        linear_combination hr
      by_cases hsc : IsSquare c
      · have hnsq_vc : ¬ IsSquare (v ^ 3 * c) :=
          (isSquare_mul_iff_of_not_isSquare hv3_ne hc hv3_nsq).not.mpr (not_not.mpr hsc)
        rw [sq_sol_count_isSquare h2 hc hsc, sq_sol_count_not_isSquare hnsq_vc]
      · have hsq_vc : IsSquare (v ^ 3 * c) :=
          (isSquare_mul_iff_of_not_isSquare hv3_ne hc hv3_nsq).mpr hsc
        rw [sq_sol_count_not_isSquare hsc,
          sq_sol_count_isSquare h2 (mul_ne_zero hv3_ne hc) hsq_vc]
  calc
    (∑ x : K,
      (((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x + B)).card +
       ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = v ^ 3 * (x ^ 3 + A * x + B))).card))
      = ∑ _x : K, 2 := Finset.sum_congr rfl fun x _ => hterm x
    _ = 2 * Fintype.card K := by simp [mul_comm]

private lemma wTrace_scale_not_sq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (A B : K) {v : K} (hv : v ≠ 0) (hnsq : ¬ IsSquare v) :
    wTrace (v ^ 2 * A) (v ^ 3 * B) = -wTrace A B := by
  have h := affinePts_scale_not_sq h2 A B hv hnsq
  unfold wTrace
  omega

private lemma card_squares_nonzero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    2 * ((Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ IsSquare v)).card =
      Fintype.card K - 1 := by
  set S := (Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ IsSquare v)
  set U := (Finset.univ : Finset K).filter (fun u : K => u ≠ 0)
  have hU_card : U.card = Fintype.card K - 1 := by
    have h1 : U = (Finset.univ : Finset K).erase 0 := by
      ext u
      simp [U]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hmaps : ∀ u ∈ U, u ^ 2 ∈ S := by
    intro u hu
    simp only [U, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨pow_ne_zero 2 hu, ⟨u, sq u⟩⟩
  have hfib : U.card = ∑ v ∈ S, (U.filter (fun u => u ^ 2 = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcard2 : ∀ v ∈ S, (U.filter (fun u => u ^ 2 = v)).card = 2 := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have heq : U.filter (fun u => u ^ 2 = v) = (Finset.univ : Finset K).filter (fun u => u ^ 2 = v) := by
      ext u
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hu
        refine ⟨?_, hu⟩
        intro h0
        apply hv.1
        rw [← hu, h0, zero_pow (by decide)]
    rw [heq]
    exact sq_sol_count_isSquare h2 hv.1 hv.2
  rw [hU_card] at hfib
  rw [Finset.sum_congr rfl hcard2] at hfib
  simp only [Finset.sum_const, smul_eq_mul] at hfib
  omega

private lemma card_nonsquares_nonzero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    2 * ((Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ ¬ IsSquare v)).card =
      Fintype.card K - 1 := by
  have hsq := card_squares_nonzero h2
  set U := (Finset.univ : Finset K).filter (fun v : K => v ≠ 0)
  have hU_card : U.card = Fintype.card K - 1 := by
    have h1 : U = (Finset.univ : Finset K).erase 0 := by
      ext u
      simp [U]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hpart : (U.filter (fun v => IsSquare v)).card + (U.filter (fun v => ¬ IsSquare v)).card =
      U.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]
      intro v h1 h2'
      exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1).2
  have h1 : U.filter (fun v => IsSquare v) =
      (Finset.univ : Finset K).filter (fun v => v ≠ 0 ∧ IsSquare v) := by
    ext v; simp [U, Finset.mem_filter]
  have h2' : U.filter (fun v => ¬ IsSquare v) =
      (Finset.univ : Finset K).filter (fun v => v ≠ 0 ∧ ¬ IsSquare v) := by
    ext v; simp [U, Finset.mem_filter]
  rw [h1, h2', hU_card] at hpart
  omega

private lemma card_v_trace_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (A0 B0 : K) {t : ℤ} (ht : t ≠ 0) :
    2 * ((Finset.univ : Finset K).filter
        (fun v : K => v ≠ 0 ∧ wTrace (v ^ 2 * A0) (v ^ 3 * B0) = t)).card =
      if wTrace A0 B0 ^ 2 = t ^ 2 then Fintype.card K - 1 else 0 := by
  set U := (Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ wTrace (v ^ 2 * A0) (v ^ 3 * B0) = t)
  by_cases hpos : wTrace A0 B0 = t
  · have hsq_eq : wTrace A0 B0 ^ 2 = t ^ 2 := by rw [hpos]
    rw [if_pos hsq_eq]
    have hU : U = (Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ IsSquare v) := by
      ext v
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, htr⟩
        refine ⟨hv, ?_⟩
        by_contra hnsq
        rw [wTrace_scale_not_sq h2 A0 B0 hv hnsq, hpos] at htr
        omega
      · rintro ⟨hv, hsq⟩
        exact ⟨hv, by rw [wTrace_scale_sq A0 B0 hv hsq, hpos]⟩
    rw [hU]
    exact card_squares_nonzero h2
  · by_cases hneg : wTrace A0 B0 = -t
    · have hsq_eq : wTrace A0 B0 ^ 2 = t ^ 2 := by rw [hneg]; ring
      rw [if_pos hsq_eq]
      have hU : U = (Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧ ¬ IsSquare v) := by
        ext v
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, htr⟩
          refine ⟨hv, ?_⟩
          intro hsq
          rw [wTrace_scale_sq A0 B0 hv hsq, hneg] at htr
          omega
        · rintro ⟨hv, hnsq⟩
          exact ⟨hv, by rw [wTrace_scale_not_sq h2 A0 B0 hv hnsq, hneg, neg_neg]⟩
      rw [hU]
      exact card_nonsquares_nonzero h2
    · have hsq_ne : wTrace A0 B0 ^ 2 ≠ t ^ 2 := by
        intro hsq
        have hfac : (wTrace A0 B0 - t) * (wTrace A0 B0 + t) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact hpos (by omega)
        · exact hneg (by omega)
      rw [if_neg hsq_ne]
      have hU : U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_cases hsq : IsSquare v
        · rw [wTrace_scale_sq A0 B0 hv.1 hsq] at hv
          exact hpos hv.2
        · rw [wTrace_scale_not_sq h2 A0 B0 hv.1 hsq] at hv
          exact hneg (by omega)
      rw [hU, Finset.card_empty, mul_zero]

private lemma card_generic_AB {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) {t : ℤ} (ht : t ≠ 0) :
    2 * ((Finset.univ : Finset (K × K)).filter
        (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
          AB.1 ≠ 0 ∧ AB.2 ≠ 0 ∧ wTrace AB.1 AB.2 = t)).card =
      (Fintype.card K - 1) *
        ((Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K) ∧
          wTrace ((3 : K) * j * ((1728 : K) - j)) ((2 : K) * j * ((1728 : K) - j) ^ 2) ^ 2 =
            t ^ 2)).card := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_charP hp5
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_charP hp5
  have h27 : (27 : K) ≠ 0 := twentyseven_ne_zero_of_charP hp5
  have h1728 : (1728 : K) ≠ 0 := c1728_ne_zero_of_charP hp5
  set LHS := (Finset.univ : Finset (K × K)).filter
    (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
      AB.1 ≠ 0 ∧ AB.2 ≠ 0 ∧ wTrace AB.1 AB.2 = t)
  set J := (Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K))
  set RHS_pairs := (Finset.univ : Finset (K × K)).filter
    (fun jv => jv.1 ≠ 0 ∧ jv.1 ≠ (1728 : K) ∧ jv.2 ≠ 0 ∧
      wTrace (jv.2 ^ 2 * ((3 : K) * jv.1 * ((1728 : K) - jv.1)))
        (jv.2 ^ 3 * ((2 : K) * jv.1 * ((1728 : K) - jv.1) ^ 2)) = t)
  have hcard_bij : LHS.card = RHS_pairs.card := by
    refine Finset.card_bij
      (fun AB _ =>
        let Δ := (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2
        let j := (1728 : K) * (4 : K) * AB.1 ^ 3 / Δ
        (j, (3 : K) * AB.2 / ((2 : K) * AB.1 * ((1728 : K) - j))))
      ?_ ?_ ?_
    · intro ⟨A, B⟩ hAB
      simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      rcases hAB with ⟨hΔ, hA, hB, htr⟩
      set Δ : K := (4 : K) * A ^ 3 + (27 : K) * B ^ 2
      set j : K := (1728 : K) * (4 : K) * A ^ 3 / Δ
      have hj0 : j ≠ 0 := by
        dsimp [j]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero h1728 h4) (pow_ne_zero 3 hA)) hΔ
      have h1728j_eq : (1728 : K) - j = (1728 : K) * (27 : K) * B ^ 2 / Δ := by
        dsimp [j]
        rw [eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
        dsimp [Δ]
        ring
      have h1728j_ne : (1728 : K) - j ≠ 0 := by
        rw [h1728j_eq]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero h1728 h27) (pow_ne_zero 2 hB)) hΔ
      have hj1728 : j ≠ (1728 : K) := by
        intro heq
        exact h1728j_ne (sub_eq_zero.mpr heq.symm)
      set v : K := (3 : K) * B / ((2 : K) * A * ((1728 : K) - j))
      have hv0 : v ≠ 0 := by
        dsimp [v]
        exact div_ne_zero (mul_ne_zero h3 hB) (mul_ne_zero (mul_ne_zero h2 hA) h1728j_ne)
      have hA_eq : v ^ 2 * ((3 : K) * j * ((1728 : K) - j)) = A := by
        dsimp [v]
        rw [h1728j_eq]
        dsimp [j]
        field_simp [h2, h3, h4, h27, h1728, hA, hB, hΔ]
        ring
      have hB_eq : v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2) = B := by
        dsimp [v]
        rw [h1728j_eq]
        dsimp [j]
        field_simp [h2, h3, h4, h27, h1728, hA, hB, hΔ]
        ring
      simp only [RHS_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hj0, hj1728, hv0, ?_⟩
      change wTrace (v ^ 2 * ((3 : K) * j * ((1728 : K) - j)))
        (v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2)) = t
      rw [hA_eq, hB_eq]
      exact htr
    · intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2' heq
      simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      set Δ1 : K := (4 : K) * A1 ^ 3 + (27 : K) * B1 ^ 2
      set j1 : K := (1728 : K) * (4 : K) * A1 ^ 3 / Δ1
      set v1 : K := (3 : K) * B1 / ((2 : K) * A1 * ((1728 : K) - j1))
      set Δ2 : K := (4 : K) * A2 ^ 3 + (27 : K) * B2 ^ 2
      set j2 : K := (1728 : K) * (4 : K) * A2 ^ 3 / Δ2
      set v2 : K := (3 : K) * B2 / ((2 : K) * A2 * ((1728 : K) - j2))
      have hj_eq : j1 = j2 := (Prod.mk.inj heq).1
      have hv_eq : v1 = v2 := (Prod.mk.inj heq).2
      have h1728j1 : (1728 : K) - j1 = (1728 : K) * (27 : K) * B1 ^ 2 / Δ1 := by
        dsimp [j1]; rw [eq_div_iff h1.1, sub_mul, div_mul_cancel₀ _ h1.1]; dsimp [Δ1]; ring
      have h1728j2 : (1728 : K) - j2 = (1728 : K) * (27 : K) * B2 ^ 2 / Δ2 := by
        dsimp [j2]; rw [eq_div_iff h2'.1, sub_mul, div_mul_cancel₀ _ h2'.1]; dsimp [Δ2]; ring
      have hA1 : v1 ^ 2 * ((3 : K) * j1 * ((1728 : K) - j1)) = A1 := by
        dsimp [v1]; rw [h1728j1]; dsimp [j1]
        field_simp [h2, h3, h4, h27, h1728, h1.2.1, h1.2.2.1, h1.1]; ring
      have hB1 : v1 ^ 3 * ((2 : K) * j1 * ((1728 : K) - j1) ^ 2) = B1 := by
        dsimp [v1]; rw [h1728j1]; dsimp [j1]
        field_simp [h2, h3, h4, h27, h1728, h1.2.1, h1.2.2.1, h1.1]; ring
      have hA2 : v2 ^ 2 * ((3 : K) * j2 * ((1728 : K) - j2)) = A2 := by
        dsimp [v2]; rw [h1728j2]; dsimp [j2]
        field_simp [h2, h3, h4, h27, h1728, h2'.2.1, h2'.2.2.1, h2'.1]; ring
      have hB2 : v2 ^ 3 * ((2 : K) * j2 * ((1728 : K) - j2) ^ 2) = B2 := by
        dsimp [v2]; rw [h1728j2]; dsimp [j2]
        field_simp [h2, h3, h4, h27, h1728, h2'.2.1, h2'.2.2.1, h2'.1]; ring
      exact Prod.ext (by rw [← hA1, ← hA2, hj_eq, hv_eq]) (by rw [← hB1, ← hB2, hj_eq, hv_eq])
    · intro ⟨j, v⟩ hjv
      simp only [RHS_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjv
      rcases hjv with ⟨hj0, hj1728, hv0, htr⟩
      have hdj : (1728 : K) - j ≠ 0 := sub_ne_zero.mpr hj1728.symm
      set A : K := v ^ 2 * ((3 : K) * j * ((1728 : K) - j))
      set B : K := v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2)
      have hA : A ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hv0) (mul_ne_zero (mul_ne_zero h3 hj0) hdj)
      have hB : B ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hv0) (mul_ne_zero (mul_ne_zero h2 hj0) (pow_ne_zero 2 hdj))
      have hΔ_eq : (4 : K) * A ^ 3 + (27 : K) * B ^ 2 =
          (4 : K) * (27 : K) * (1728 : K) * v ^ 6 * j ^ 2 * ((1728 : K) - j) ^ 3 := by
        dsimp [A, B]; ring
      have hΔ : (4 : K) * A ^ 3 + (27 : K) * B ^ 2 ≠ 0 := by
        rw [hΔ_eq]
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h27) h1728) (pow_ne_zero 6 hv0))
            (pow_ne_zero 2 hj0)) (pow_ne_zero 3 hdj)
      refine ⟨(A, B), ?_, ?_⟩
      · simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hΔ, hA, hB, htr⟩
      · have hj_back : (1728 : K) * (4 : K) * A ^ 3 / ((4 : K) * A ^ 3 + (27 : K) * B ^ 2) = j := by
          rw [hΔ_eq]
          dsimp [A]
          field_simp [h4, h27, h1728, hv0, hj0, hdj]
          ring
        have hv_back : (3 : K) * B / ((2 : K) * A * ((1728 : K) - j)) = v := by
          dsimp [A, B]
          field_simp [h2, h3, hv0, hj0, hdj]
        refine Prod.ext hj_back ?_
        dsimp only
        rw [hj_back]
        exact hv_back
  rw [hcard_bij]
  have hRHS_sum : RHS_pairs.card =
      ∑ j ∈ J, ((Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧
        wTrace (v ^ 2 * ((3 : K) * j * ((1728 : K) - j)))
          (v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2)) = t)).card := by
    have hbi : RHS_pairs = J.biUnion (fun j =>
        ((Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧
          wTrace (v ^ 2 * ((3 : K) * j * ((1728 : K) - j)))
            (v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2)) = t)).map
          ⟨fun v => (j, v), fun v1 v2 h => (Prod.mk.inj h).2⟩) := by
      ext ⟨j, v⟩
      simp only [RHS_pairs, J, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hj0, hj1728, hv0, htr⟩
        exact ⟨j, ⟨hj0, hj1728⟩, v, ⟨hv0, htr⟩, rfl⟩
      · rintro ⟨j', ⟨hj0, hj1728⟩, v', ⟨hv0, htr⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hj0, hj1728, hv0, htr⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_map]
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      obtain ⟨v1, _, rfl⟩ := hp1
      obtain ⟨v2, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [hRHS_sum, Finset.mul_sum]
  have hsum_eq :
      (∑ j ∈ J, 2 * ((Finset.univ : Finset K).filter (fun v : K => v ≠ 0 ∧
        wTrace (v ^ 2 * ((3 : K) * j * ((1728 : K) - j)))
          (v ^ 3 * ((2 : K) * j * ((1728 : K) - j) ^ 2)) = t)).card) =
      ∑ j ∈ J, (if wTrace ((3 : K) * j * ((1728 : K) - j))
          ((2 : K) * j * ((1728 : K) - j) ^ 2) ^ 2 = t ^ 2
        then Fintype.card K - 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact card_v_trace_eq h2 _ _ ht
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_comm]
  congr 2
  ext j
  simp [J, and_assoc]

private lemma hurwitzH_split (D : ℕ) (hD : 0 < D) :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
      ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
          let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
          if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
            if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
            else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
          else 0
        else 0) =
      (if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 4 * (g : ℤ) ^ 2 then (1 : ℚ) / 2 else 0) +
      (if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 3 * (g : ℤ) ^ 2 then (1 : ℚ) / 3 else 0) +
      ((∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then 1 else 0
          else 0 : ℕ) : ℚ) := by
  have hpointwise : ∀ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)), ∀ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
      (if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
        let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
        if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
          if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
          else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
        else 0
      else 0) =
      (if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
          (a : ℤ) = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) ∧ b = 0 then (1 : ℚ) / 2 else 0) +
      (if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
          (a : ℤ) = b ∧ b = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) then (1 : ℚ) / 3 else 0) +
      ((if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
          let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
          if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
              ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then (1 : ℕ) else 0
        else 0 : ℕ) : ℚ) := by
    intro a ha b _
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
    by_cases hdvd : (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2)
    · simp only [hdvd, ↓reduceIte, true_and]
      set c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
      by_cases h1 : (a : ℤ) = c ∧ b = 0
      · have hred : (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) := by
          refine ⟨by omega, fun _ => by omega⟩
        have h2 : ¬ ((a : ℤ) = b ∧ b = c) := by omega
        have hnot3 : ¬ ((a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
            ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c)) := fun h => h.2.2.1 h1
        rw [if_pos hred, if_pos h1, if_pos h1, if_neg h2, if_neg hnot3]
        norm_num
      · by_cases h2 : (a : ℤ) = b ∧ b = c
        · have hred : (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) := by
            refine ⟨by omega, fun _ => by omega⟩
          have hnot3 : ¬ ((a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
              ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c)) := fun h => h.2.2.2 h2
          rw [if_pos hred, if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg hnot3]
          norm_num
        · by_cases hred : (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b)
          · have h3 : (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) := ⟨hred.1, hred.2, h1, h2⟩
            rw [if_pos hred, if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_pos h3]
            norm_num
          · have hnot3 : ¬ ((a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c)) :=
              fun h => hred ⟨h.1, h.2.1⟩
            rw [if_neg hred, if_neg h1, if_neg h2, if_neg hnot3]
            norm_num
    · simp [hdvd]
  have hsum_split :
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
              if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
              else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
            else 0
          else 0) =
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) ∧ b = 0 then (1 : ℚ) / 2 else 0) +
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = b ∧ b = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) then (1 : ℚ) / 3 else 0) +
      ((∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then (1 : ℕ) else 0
          else 0 : ℕ) : ℚ) := by
    calc
      _ = ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
            ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
              ((if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
                  (a : ℤ) = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) ∧ b = 0 then (1 : ℚ) / 2 else 0) +
               (if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
                  (a : ℤ) = b ∧ b = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) then (1 : ℚ) / 3 else 0) +
               ((if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
                  let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
                  if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                      ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then (1 : ℕ) else 0
                else 0 : ℕ) : ℚ)) := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpointwise a ha b hb
      _ = _ := by
          simp only [Finset.sum_add_distrib, Nat.cast_sum]
  rw [hsum_split]
  have hpart4 :
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) ∧ b = 0 then (1 : ℚ) / 2 else 0) =
        if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 4 * (g : ℤ) ^ 2 then (1 : ℚ) / 2 else 0 := by
    have hinner : ∀ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        (∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) ∧ b = 0 then (1 : ℚ) / 2 else 0) =
        if (D : ℤ) = 4 * (a : ℤ) ^ 2 then (1 : ℚ) / 2 else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(a : ℤ)) (a : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, and_true]
        have hiff : ((4 * (a : ℤ)) ∣ (D : ℤ) ∧ (a : ℤ) = (D : ℤ) / (4 * (a : ℤ))) ↔
            (D : ℤ) = 4 * (a : ℤ) ^ 2 := by
          constructor
          · rintro ⟨hd, heq⟩
            have hm := Int.mul_ediv_cancel' hd
            rw [← heq] at hm
            linarith [sq (a : ℤ)]
          · intro hD4
            have ha_ne : 4 * (a : ℤ) ≠ 0 := by omega
            refine ⟨⟨(a : ℤ), by rw [hD4]; ring⟩, ?_⟩
            rw [hD4]
            have : 4 * (a : ℤ) ^ 2 = (4 * (a : ℤ)) * (a : ℤ) := by ring
            rw [this, Int.mul_ediv_cancel_left _ ha_ne]
        simp [hiff]
      · intro b _ hb0
        simp [hb0]
      · intro hnot
        exact absurd h0mem hnot
    rw [Finset.sum_congr rfl hinner]
    by_cases hex : ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 4 * (g : ℤ) ^ 2
    · rw [if_pos hex]
      obtain ⟨g, hgpos, hDg⟩ := hex
      have hg_mem : g ∈ Finset.Icc 1 (Nat.sqrt (D / 3)) := by
        rw [Finset.mem_Icc]
        refine ⟨hgpos, Nat.le_sqrt.mpr ?_⟩
        have hDnat : D = 4 * g ^ 2 := by exact_mod_cast hDg
        rw [hDnat, sq]
        omega
      rw [Finset.sum_eq_single g]
      · rw [if_pos hDg]
      · intro a _ hag
        rw [if_neg]
        intro hDa
        have hsq : (a : ℤ) ^ 2 = (g : ℤ) ^ 2 := by linarith
        have hnat : a * a = g * g := by
          have : ((a * a : ℕ) : ℤ) = ((g * g : ℕ) : ℤ) := by
            push_cast; nlinarith [hsq]
          exact_mod_cast this
        have : a = g := by nlinarith
        exact hag this
      · intro hnot
        exact absurd hg_mem hnot
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [if_neg]
      intro hDa
      exact hex ⟨a, (Finset.mem_Icc.mp ha).1, hDa⟩
  have hpart3 :
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = b ∧ b = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) then (1 : ℚ) / 3 else 0) =
        if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 3 * (g : ℤ) ^ 2 then (1 : ℚ) / 3 else 0 := by
    have hinner : ∀ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        (∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) ∧
              (a : ℤ) = b ∧ b = ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) then (1 : ℚ) / 3 else 0) =
        if (D : ℤ) = 3 * (a : ℤ) ^ 2 then (1 : ℚ) / 3 else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hamem : (a : ℤ) ∈ Finset.Icc (-(a : ℤ)) (a : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (a : ℤ)]
      · simp only [true_and]
        have hiff : ((4 * (a : ℤ)) ∣ ((D : ℤ) + (a : ℤ) ^ 2) ∧
            (a : ℤ) = ((D : ℤ) + (a : ℤ) ^ 2) / (4 * (a : ℤ))) ↔
            (D : ℤ) = 3 * (a : ℤ) ^ 2 := by
          constructor
          · rintro ⟨hd, heq⟩
            have hm := Int.mul_ediv_cancel' hd
            rw [← heq] at hm
            linarith [sq (a : ℤ)]
          · intro hD3
            have ha_ne : 4 * (a : ℤ) ≠ 0 := by omega
            refine ⟨⟨(a : ℤ), by rw [hD3]; ring⟩, ?_⟩
            rw [hD3]
            have : 3 * (a : ℤ) ^ 2 + (a : ℤ) ^ 2 = (4 * (a : ℤ)) * (a : ℤ) := by ring
            rw [this, Int.mul_ediv_cancel_left _ ha_ne]
        simp [hiff]
      · intro b _ hba
        have : (a : ℤ) ≠ b := fun h => hba h.symm
        simp [this]
      · intro hnot
        exact absurd hamem hnot
    rw [Finset.sum_congr rfl hinner]
    by_cases hex : ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 3 * (g : ℤ) ^ 2
    · rw [if_pos hex]
      obtain ⟨g, hgpos, hDg⟩ := hex
      have hg_mem : g ∈ Finset.Icc 1 (Nat.sqrt (D / 3)) := by
        rw [Finset.mem_Icc]
        refine ⟨hgpos, Nat.le_sqrt.mpr ?_⟩
        have hDnat : D = 3 * g ^ 2 := by exact_mod_cast hDg
        rw [hDnat, sq]
        omega
      rw [Finset.sum_eq_single g]
      · rw [if_pos hDg]
      · intro a _ hag
        rw [if_neg]
        intro hDa
        have hsq : (a : ℤ) ^ 2 = (g : ℤ) ^ 2 := by linarith
        have hnat : a * a = g * g := by
          have : ((a * a : ℕ) : ℤ) = ((g * g : ℕ) : ℤ) := by
            push_cast; nlinarith [hsq]
          exact_mod_cast this
        have : a = g := by nlinarith
        exact hag this
      · intro hnot
        exact absurd hg_mem hnot
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [if_neg]
      intro hDa
      exact hex ⟨a, (Finset.mem_Icc.mp ha).1, hDa⟩
  rw [hpart4, hpart3]

end Helpers

/-- Exact trace count for `j = 1728` short Weierstrass curves `y^2 = x^3 + A*x` (`A != 0`)
over finite fields of cardinality `p ^ (m + 1)` (`p >= 5`) at ordinary traces `p ∤ t`. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      4 * ((Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t)).card =
        if ∃ g : ℕ, 0 < g ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 4 * (g : ℤ) ^ 2
        then p ^ (m + 1) - 1 else 0

/-- Exact trace count for `j = 0` short Weierstrass curves `y^2 = x^3 + B` (`B != 0`)
over finite fields of cardinality `p ^ (m + 1)` (`p >= 5`) at ordinary traces `p ∤ t`. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      6 * ((Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t)).card =
        if ∃ g : ℕ, 0 < g ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 3 * (g : ℤ) ^ 2
        then p ^ (m + 1) - 1 else 0

/-- Generic Deuring ordinary `j`-invariant count: for `p >= 5`, `|K| = p ^ (m + 1)`, and
ordinary trace `t` (`t^2 <= 4*q`, `p ∤ t`), the number of `j in K \ {0, 1728}` whose canonical
Weierstrass curve `y^2 = x^3 + 3*j*(1728 - j)*x + 2*j*(1728 - j)^2` has trace `±t` equals the
number of reduced positive definite binary quadratic forms `(a, b, c)` of discriminant
`-(4*q - t^2)` excluding `(a, 0, a)` and `(a, a, a)`. -/
def H3 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      let D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
      ((Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K) ∧
        ((p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 =
              xy.1 ^ 3 + (3 : K) * j * ((1728 : K) - j) * xy.1 +
                (2 : K) * j * ((1728 : K) - j) ^ 2)).card : ℤ)) ^ 2 = t ^ 2)).card =
      ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then 1 else 0
          else 0

theorem main : H1 → H2 → H3 →
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1728 h0 hGen
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1.H2
  intro p hp hp5 m K _ _ hcard
  dsimp only
  intro t htsq htndvd
  letI := Classical.decEq K
  unfold H1 at h1728
  unfold H2 at h0
  unfold H3 at hGen
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  haveI : CharP K p := charP_of_card hp_nat hcard
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_charP hp5
  have h27 : (27 : K) ≠ 0 := twentyseven_ne_zero_of_charP hp5
  have ht0 : t ≠ 0 := fun h0' => htndvd (by rw [h0']; exact dvd_zero _)
  have hq1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp_nat.pos
  have hD_pos_int : 0 < 4 * (p ^ (m + 1) : ℤ) - t ^ 2 := by
    by_contra hle
    have heq : t ^ 2 = 4 * (p ^ (m + 1) : ℤ) := by omega
    have hpdvd : (p : ℤ) ∣ t ^ 2 := by
      refine ⟨4 * (p ^ m : ℤ), ?_⟩
      rw [heq]
      ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_nat
    exact htndvd (hp_int.dvd_of_dvd_pow hpdvd)
  set D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
  have hD_cast : (D : ℤ) = 4 * (p ^ (m + 1) : ℤ) - t ^ 2 :=
    Int.toNat_of_nonneg (by omega)
  have hD_pos : 0 < D := by omega
  have hD_ne : D ≠ 0 := hD_pos.ne'
  -- Partition smooth pairs (A, B) of trace t into B = 0, A = 0, and A != 0 ∧ B != 0
  set S_all : Finset (K × K) :=
    (Finset.univ : Finset (K × K)).filter
      (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧ wTrace AB.1 AB.2 = t)
  set S_B0 : Finset (K × K) :=
    (Finset.univ : Finset (K × K)).filter
      (fun AB => AB.1 ≠ 0 ∧ AB.2 = 0 ∧ wTrace AB.1 AB.2 = t)
  set S_A0 : Finset (K × K) :=
    (Finset.univ : Finset (K × K)).filter
      (fun AB => AB.1 = 0 ∧ AB.2 ≠ 0 ∧ wTrace AB.1 AB.2 = t)
  set S_gen : Finset (K × K) :=
    (Finset.univ : Finset (K × K)).filter
      (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
        AB.1 ≠ 0 ∧ AB.2 ≠ 0 ∧ wTrace AB.1 AB.2 = t)
  have hpart : S_all.card = S_B0.card + S_A0.card + S_gen.card := by
    have hunion : S_all = (S_B0 ∪ S_A0) ∪ S_gen := by
      ext ⟨A, B⟩
      simp only [S_all, S_B0, S_A0, S_gen, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hΔ, htr⟩
        by_cases hA : A = 0
        · by_cases hB : B = 0
          · exfalso; apply hΔ; simp [hA, hB]
          · left; right; exact ⟨hA, hB, htr⟩
        · by_cases hB : B = 0
          · left; left; exact ⟨hA, hB, htr⟩
          · right; exact ⟨hΔ, hA, hB, htr⟩
      · rintro ((⟨hA, hB, htr⟩ | ⟨hA, hB, htr⟩) | ⟨hΔ, _, _, htr⟩)
        · refine ⟨?_, htr⟩
          simp only [hB, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero]
          exact mul_ne_zero h4 (pow_ne_zero 3 hA)
        · refine ⟨?_, htr⟩
          simp only [hA, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add]
          exact mul_ne_zero h27 (pow_ne_zero 2 hB)
        · exact ⟨hΔ, htr⟩
    have hdisj1 : Disjoint S_B0 S_A0 := by
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h1 h2
      simp only [S_B0, S_A0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2.1
    have hdisj2 : Disjoint (S_B0 ∪ S_A0) S_gen := by
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h1 h2
      simp only [S_B0, S_A0, S_gen, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with hB0 | hA0
      · exact h2.2.2.1 hB0.2.1
      · exact h2.2.1 hA0.1
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have htrace_cast : ∀ A B : K,
      wTrace A B = (p ^ (m + 1) : ℤ) -
        (((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card : ℤ) := by
    intro A B
    unfold wTrace affinePts
    rw [hcard]
    push_cast
    rfl
  have hS_B0_card : S_B0.card =
      ((Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t)).card := by
    refine Finset.card_bij (fun AB _ => AB.1) ?_ ?_ ?_
    · intro ⟨A, B⟩ hAB
      simp only [S_B0, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
      refine ⟨hAB.1, ?_⟩
      rw [hAB.2.1, htrace_cast] at hAB
      simpa using hAB.2.2
    · intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hA
      simp only [S_B0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Prod.ext hA (h1.2.1.trans h2.2.1.symm)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine ⟨(A, 0), ?_, rfl⟩
      simp only [S_B0, Finset.mem_filter, Finset.mem_univ, true_and, htrace_cast]
      exact ⟨hA.1, by simpa using hA.2⟩
  have hS_A0_card : S_A0.card =
      ((Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t)).card := by
    refine Finset.card_bij (fun AB _ => AB.2) ?_ ?_ ?_
    · intro ⟨A, B⟩ hAB
      simp only [S_A0, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
      refine ⟨hAB.2.1, ?_⟩
      rw [hAB.1, htrace_cast] at hAB
      simpa using hAB.2.2
    · intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hB
      simp only [S_A0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Prod.ext (h1.1.trans h2.1.symm) hB
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨(0, B), ?_, rfl⟩
      simp only [S_A0, Finset.mem_filter, Finset.mem_univ, true_and, htrace_cast]
      exact ⟨hB.1, by simpa using hB.2⟩
  have h1_eq := h1728 p hp hp5 m K hcard t htsq htndvd
  have h2_eq := h0 p hp hp5 m K hcard t htsq htndvd
  have h3_eq := hGen p hp hp5 m K hcard t htsq htndvd
  have hgen_eq := card_generic_AB (K := K) hp5 ht0
  have hS_all_eq :
      ((Finset.univ : Finset (K × K)).filter
        (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ) = t)).card =
        S_all.card := by
    congr 1
    ext AB
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, htrace_cast]
  have hS_B0_Q : (S_B0.card : ℚ) =
      (((p ^ (m + 1) : ℚ) - 1) / 2) *
        (if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 4 * (g : ℤ) ^ 2 then (1 : ℚ) / 2 else 0) := by
    rw [hS_B0_card]
    rw [hD_cast]
    have hcast : (4 : ℚ) * (((Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t)).card : ℚ) =
        ((if ∃ g : ℕ, 0 < g ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 4 * (g : ℤ) ^ 2
          then p ^ (m + 1) - 1 else 0 : ℕ) : ℚ) := by
      exact_mod_cast h1_eq
    split_ifs at hcast ⊢
    · have hsub : ((p ^ (m + 1) - 1 : ℕ) : ℚ) = (p ^ (m + 1) : ℚ) - 1 := by
        rw [Nat.cast_sub hq1]
        push_cast
        rfl
      rw [hsub] at hcast
      linarith
    · simp only [Nat.cast_zero] at hcast
      linarith
  have hS_A0_Q : (S_A0.card : ℚ) =
      (((p ^ (m + 1) : ℚ) - 1) / 2) *
        (if ∃ g : ℕ, 0 < g ∧ (D : ℤ) = 3 * (g : ℤ) ^ 2 then (1 : ℚ) / 3 else 0) := by
    rw [hS_A0_card]
    rw [hD_cast]
    have hcast : (6 : ℚ) * (((Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t)).card : ℚ) =
        ((if ∃ g : ℕ, 0 < g ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 3 * (g : ℤ) ^ 2
          then p ^ (m + 1) - 1 else 0 : ℕ) : ℚ) := by
      exact_mod_cast h2_eq
    split_ifs at hcast ⊢
    · have hsub : ((p ^ (m + 1) - 1 : ℕ) : ℚ) = (p ^ (m + 1) : ℚ) - 1 := by
        rw [Nat.cast_sub hq1]
        push_cast
        rfl
      rw [hsub] at hcast
      linarith
    · simp only [Nat.cast_zero] at hcast
      linarith
  have hS_gen_Q : (S_gen.card : ℚ) =
      (((p ^ (m + 1) : ℚ) - 1) / 2) *
        ((∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
          ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
            if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
              let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
              if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                  ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then (1 : ℕ) else 0
            else 0 : ℕ) : ℚ) := by
    have hgen_match :
        ((Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K) ∧
          wTrace ((3 : K) * j * ((1728 : K) - j))
            ((2 : K) * j * ((1728 : K) - j) ^ 2) ^ 2 = t ^ 2)).card =
        ((Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K) ∧
          ((p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 =
                xy.1 ^ 3 + (3 : K) * j * ((1728 : K) - j) * xy.1 +
                  (2 : K) * j * ((1728 : K) - j) ^ 2)).card : ℤ)) ^ 2 = t ^ 2)).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrace_cast]
    have hnat : 2 * S_gen.card = (p ^ (m + 1) - 1) *
        (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
          ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
            if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
              let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
              if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                  ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then 1 else 0
            else 0) := by
      dsimp only [S_gen]
      rw [hgen_eq, hcard, hgen_match]
      simpa only [D] using congrArg ((p ^ (m + 1) - 1) * ·) h3_eq
    have hcast : (2 : ℚ) * (S_gen.card : ℚ) =
        ((p ^ (m + 1) - 1 : ℕ) : ℚ) *
          ((∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
            ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
              if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
                let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
                if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
                    ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then (1 : ℕ) else 0
              else 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hsub : ((p ^ (m + 1) - 1 : ℕ) : ℚ) = (p ^ (m + 1) : ℚ) - 1 := by
      rw [Nat.cast_sub hq1]
      push_cast
      rfl
    rw [hsub] at hcast
    linarith
  rw [hS_all_eq, hpart]
  push_cast
  rw [hS_B0_Q, hS_A0_Q, hS_gen_Q]
  change _ = (((p ^ (m + 1) : ℚ) - 1) / 2) *
    (if D = 0 then -(1 : ℚ) / 12
      else ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
              if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
              else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
            else 0
          else 0)
  rw [if_neg hD_ne, hurwitzH_split D hD_pos]
  ring

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1
