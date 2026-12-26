import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Zify
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1`:
exact trace count for `j = 1728` short Weierstrass curves `y^2 = x^3 + A*x` (`A != 0`) over
finite fields `K` of cardinality `q = p ^ (m + 1)` (`p >= 5`) at ordinary traces `p ∤ t`.

We treat `q % 4 = 3` via the `x ↦ -x` symmetry (forcing trace `0`). For `q % 4 = 1`, we build a
quartic character `chi : K → GaussianInt`, express the trace in terms of the Jacobi sum
`J = ∑ chi(v) * eta(1 - v)` with `J.norm = q`, handle `p % 4 = 3` by primality of `p` in `ℤ[i]`,
and handle `p % 4 = 1` by proving `p ∤ wTrace 1 0` via the `(q - 1)`-th coefficient of
`(X^3 + X)^((q - 1) / 2)` in `K[X]` together with unique factorization in `GaussianInt`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

open Polynomial Classical

section Basic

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

private lemma two_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private def iG : GaussianInt := ⟨0, 1⟩

private lemma gaussian_norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm]; ring

private lemma iG_sq : iG ^ 2 = -1 := by
  ext <;> decide

private lemma iG_pow_four : iG ^ 4 = 1 := by
  ext <;> decide

private lemma star_iG : star iG = -iG := by
  ext <;> decide

private lemma iG_pow_three : iG ^ 3 = -iG := by
  ext <;> decide

private lemma iG_pow_mod_four (n : ℕ) : iG ^ n = iG ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, iG_pow_four, one_pow, one_mul]

private def eta {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

private lemma eta_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    eta (0 : K) = 0 := by
  simp [eta]

private lemma eta_one {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    eta (1 : K) = 1 := by
  simp [eta, IsSquare.one]

private lemma isSquare_mul_iff_of_not_isSquare {K : Type} [Field K] [Fintype K]
    {v c : K} (hv : v ≠ 0) (hc : c ≠ 0) (hnv : ¬ IsSquare v) :
    IsSquare (v * c) ↔ ¬ IsSquare c := by
  constructor
  · intro hvc hsc
    obtain ⟨a, ha⟩ := hvc
    obtain ⟨b, hb⟩ := hsc
    have hb0 : b ≠ 0 := fun h0 => hc (by simp [hb, h0])
    apply hnv
    refine ⟨a / b, ?_⟩
    have hmul : v * (b * b) = a * a := by rw [← hb, ha]
    field_simp [hb0]
    linear_combination hmul
  · intro hnc
    by_contra hnvc
    have hsq_u : ∀ x : Kˣ, IsSquare (x : K) ↔ IsSquare x := by
      intro x
      constructor
      · rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := fun h0 => x.ne_zero (by simpa [h0] using ha)
        exact ⟨Units.mk0 a ha0, Units.ext ha⟩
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
      intro ⟨k, hk⟩
      exact hnv' ⟨g ^ k, by rw [← zpow_add, ← hk, hkv]⟩
    have hkc_odd : ¬ Even kc := by
      intro ⟨k, hk⟩
      exact hnc' ⟨g ^ k, by rw [← zpow_add, ← hk, hkc]⟩
    have hsum_even : Even (kv + kc) := by
      rw [Int.even_iff] at hkv_odd hkc_odd ⊢
      omega
    obtain ⟨k, hk⟩ := hsum_even
    apply hnvc
    refine ⟨(g ^ k : Kˣ), ?_⟩
    have hprod : uv * uc = g ^ k * g ^ k := by
      rw [← zpow_add, ← hk, zpow_add, hkv, hkc]
    simpa [uv, uc] using congrArg Units.val hprod

private lemma eta_mul {K : Type} [Field K] [Fintype K] [DecidableEq K] (x y : K) :
    eta (x * y) = eta x * eta y := by
  by_cases hx : x = 0
  · simp [hx, eta]
  · by_cases hy : y = 0
    · simp [hy, eta]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [eta, hx, hy, hxy, ↓reduceIte]
      by_cases hsx : IsSquare x
      · by_cases hsy : IsSquare y
        · have hsxy : IsSquare (x * y) := hsx.mul hsy
          simp [hsx, hsy, hsxy]
        · have hnsxy : ¬ IsSquare (x * y) := by
            intro hxy'
            have := (isSquare_mul_iff_of_not_isSquare hy hx hsy).mp (by rwa [mul_comm])
            exact this hsx
          simp [hsx, hsy, hnsxy]
      · by_cases hsy : IsSquare y
        · have hnsxy : ¬ IsSquare (x * y) :=
            (isSquare_mul_iff_of_not_isSquare hx hy hsx).not.mpr (not_not.mpr hsy)
          simp [hsx, hsy, hnsxy]
        · have hsxy : IsSquare (x * y) :=
            (isSquare_mul_iff_of_not_isSquare hx hy hsx).mpr hsy
          simp [hsx, hsy, hsxy]

private lemma eta_sq_of_ne_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {x : K} (hx : x ≠ 0) : eta (x ^ 2) = 1 := by
  simp [eta, pow_ne_zero 2 hx, IsSquare.sq x]

private lemma sq_sol_count_eq_one_add_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (c : K) :
    (((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c)).card : ℤ) = 1 + eta c := by
  by_cases hc : c = 0
  · subst hc
    have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [h, Finset.card_singleton, eta_zero]
    norm_num
  · by_cases hsq : IsSquare c
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := fun h0 => hc (by simp [h0])
      have hrne : r ≠ -r := fun heq => mul_ne_zero h2 hr (by linear_combination heq)
      have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = r * r) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have hfac : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · left; linear_combination h1
          · right; linear_combination h2'
        · rintro (rfl | rfl) <;> ring
      rw [h, Finset.card_pair hrne]
      simp [eta, hc, IsSquare.mul_self r]
    · have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [h, Finset.card_empty]
      simp [eta, hc, hsq]

private lemma trace_A0_eq_neg_sum_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (A : K) :
    (Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) =
      - ∑ x : K, eta (x ^ 3 + A * x) := by
  have hpts : ((Finset.univ : Finset (K × K)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card =
      ∑ x : K, ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x)).card := by
    have hbi : (Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1) =
        (Finset.univ : Finset K).biUnion (fun x =>
          ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x)).map
            ⟨fun y => (x, y), fun y1 y2 h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨x', y', h, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
    · intro x1 _ x2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      obtain ⟨y1, _, rfl⟩ := hp1
      obtain ⟨y2, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [hpts]
  push_cast
  have hsum : (∑ x : K,
      (((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + A * x)).card : ℤ)) =
      (Fintype.card K : ℤ) + ∑ x : K, eta (x ^ 3 + A * x) := by
    calc
      _ = ∑ x : K, (1 + eta (x ^ 3 + A * x)) :=
          Finset.sum_congr rfl fun x _ => sq_sol_count_eq_one_add_eta h2 _
      _ = (∑ _x : K, (1 : ℤ)) + ∑ x : K, eta (x ^ 3 + A * x) := Finset.sum_add_distrib
      _ = (Fintype.card K : ℤ) + ∑ x : K, eta (x ^ 3 + A * x) := by simp
  linarith

private lemma exists_nonsquare {K : Type} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ ¬ IsSquare d := by
  have hcyc : IsCyclic Kˣ := inferInstance
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : K), g.ne_zero, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := fun h0 => g.ne_zero (by simpa [h0] using ha)
  set ua : Kˣ := Units.mk0 a ha0
  obtain ⟨k, hk⟩ := hg ua
  change g ^ k = ua at hk
  have hord : orderOf g = Fintype.card Kˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hcard_u : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
  have hne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have heven : 2 ∣ Fintype.card Kˣ := by
    set neg1 : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
    have hord2 : orderOf neg1 = 2 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by ext; simp [neg1], fun m hm2 hm0 => ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      intro h1
      exact hne1 (by simpa [neg1] using congrArg Units.val h1)
    rw [← hord2]
    exact orderOf_dvd_card
  have hg_eq : g = g ^ (2 * k) := by
    rw [mul_comm, zpow_mul, zpow_two, hk]
    ext
    exact ha
  have hpow : g ^ (2 * k - 1) = 1 := by
    rw [zpow_sub, zpow_one, ← hg_eq, mul_inv_cancel]
  have hdvd : (orderOf g : ℤ) ∣ (2 * k - 1) := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  have h2dvd : (2 : ℤ) ∣ (2 * k - 1) := dvd_trans (by exact_mod_cast (hord ▸ heven)) hdvd
  omega

private lemma sum_eta_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    ∑ x : K, eta x = 0 := by
  obtain ⟨d, hd0, hdnsq⟩ := exists_nonsquare h2
  have hdet : eta d = -1 := by simp [eta, hd0, hdnsq]
  have hshift : (∑ x : K, eta x) = ∑ x : K, eta (d * x) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ d hd0) _ _ (fun _ => rfl)).symm
  have hmul : (∑ x : K, eta (d * x)) = -(∑ x : K, eta x) := by
    calc
      (∑ x : K, eta (d * x)) = ∑ x : K, eta d * eta x := Finset.sum_congr rfl fun x _ => eta_mul d x
      _ = eta d * ∑ x : K, eta x := (Finset.mul_sum _ _ _).symm
      _ = -(∑ x : K, eta x) := by rw [hdet]; ring
  omega

private lemma not_isSquare_neg_one_of_not_dvd_four {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (h4ndvd : ¬ (4 ∣ Fintype.card K - 1)) : ¬ IsSquare (-1 : K) := by
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have : (-1 : K) = 0 := by simpa [h0] using ha
    exact neg_ne_zero.mpr one_ne_zero this
  set ua : Kˣ := Units.mk0 a ha0
  have ha2 : ua ^ 2 = Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero) := by
    ext; simpa [ua, sq] using ha.symm
  have ha4 : ua ^ 4 = 1 := by
    have : ua ^ 4 = (ua ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this, ha2]
    ext; simp
  have hne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hord : orderOf ua = 4 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨ha4, fun m hm4 hm0 => ?_⟩
    interval_cases m
    · intro h1
      have : a = 1 := by simpa [ua] using congrArg Units.val h1
      have : (-1 : K) = 1 := by rw [ha, this, mul_one]
      exact hne1 this
    · intro h2'
      rw [ha2] at h2'
      exact hne1 (congrArg Units.val h2')
    · intro h3
      have h1 : ua = 1 := by
        calc ua = 1 * ua := (one_mul ua).symm
          _ = ua ^ 3 * ua := by rw [h3]
          _ = ua ^ 4 := by rw [← pow_succ]
          _ = 1 := ha4
      have : a = 1 := by simpa [ua] using congrArg Units.val h1
      have : (-1 : K) = 1 := by rw [ha, this, mul_one]
      exact hne1 this
  have hdvd : 4 ∣ Fintype.card Kˣ := hord ▸ orderOf_dvd_card
  rw [Fintype.card_units] at hdvd
  exact h4ndvd hdvd

end Basic

section QuarticChar

private lemma exists_nat_pow_eq_of_generator {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : G) :
    ∃ n : ℕ, g ^ n = x := by
  obtain ⟨k, hk⟩ := hg x
  change g ^ k = x at hk
  have hpos : 0 < orderOf g := orderOf_pos g
  have hmod : g ^ (k % (orderOf g : ℤ)) = g ^ k := by
    conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  have hnn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hmod, hk]

private noncomputable def qChar {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (x : K) : GaussianInt :=
  if h : x = 0 then 0
  else iG ^ (Classical.choose (exists_nat_pow_eq_of_generator g hg (Units.mk0 x h)))

private lemma qChar_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    qChar g hg 0 = 0 := by
  simp [qChar]

private lemma qChar_pow_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h4 : 4 ∣ Fintype.card K - 1) (n : ℕ) :
    qChar g hg ((g ^ n : Kˣ) : K) = iG ^ n := by
  have hne : ((g ^ n : Kˣ) : K) ≠ 0 := (g ^ n).ne_zero
  simp only [qChar, hne, ↓reduceDIte]
  set k : ℕ := Classical.choose (exists_nat_pow_eq_of_generator g hg (Units.mk0 ((g ^ n : Kˣ) : K) hne))
  have hk : g ^ k = g ^ n := by
    have hspec := Classical.choose_spec (exists_nat_pow_eq_of_generator g hg (Units.mk0 ((g ^ n : Kˣ) : K) hne))
    ext
    simpa using congrArg Units.val hspec
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hdiff : g ^ ((k : ℤ) - (n : ℤ)) = 1 := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, hk, mul_inv_cancel]
  have hdvd : (orderOf g : ℤ) ∣ ((k : ℤ) - (n : ℤ)) := orderOf_dvd_iff_zpow_eq_one.mpr hdiff
  have h4dvd : (4 : ℤ) ∣ ((k : ℤ) - (n : ℤ)) := dvd_trans (by exact_mod_cast (hord ▸ h4)) hdvd
  have hmod : k % 4 = n % 4 := by omega
  rw [iG_pow_mod_four k, iG_pow_mod_four n, hmod]

private lemma qChar_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1) :
    qChar g hg 1 = 1 := by
  simpa using qChar_pow_eq g hg h4 0

private lemma qChar_mul {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    (x y : K) : qChar g hg (x * y) = qChar g hg x * qChar g hg y := by
  by_cases hx : x = 0
  · simp [hx, qChar_zero]
  · by_cases hy : y = 0
    · simp [hy, qChar_zero]
    · obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
      obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 y hy)
      have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
      have hy' : y = ((g ^ b : Kˣ) : K) := (congrArg Units.val hb).symm
      have hxy' : x * y = ((g ^ (a + b) : Kˣ) : K) := by
        rw [hx', hy', pow_add]; rfl
      rw [hxy', hx', hy', qChar_pow_eq g hg h4 (a + b), qChar_pow_eq g hg h4 a,
        qChar_pow_eq g hg h4 b, pow_add]

private lemma qChar_mem_mu4 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    {x : K} (hx : x ≠ 0) :
    qChar g hg x = 1 ∨ qChar g hg x = iG ∨ qChar g hg x = -1 ∨ qChar g hg x = -iG := by
  obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
  have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
  rw [hx', qChar_pow_eq g hg h4 a, iG_pow_mod_four a]
  have hm : a % 4 < 4 := Nat.mod_lt a (by omega)
  interval_cases (a % 4)
  · left; simp
  · right; left; simp
  · right; right; left; exact iG_sq
  · right; right; right; exact iG_pow_three

private lemma qChar_sq_eq_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    (x : K) : qChar g hg x ^ 2 = (eta x : GaussianInt) := by
  by_cases hx : x = 0
  · simp [hx, qChar_zero, eta_zero]
  · obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
    have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
    rw [hx', qChar_pow_eq g hg h4 a]
    have hord : orderOf g = Fintype.card K - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hsq_iff : IsSquare ((g ^ a : Kˣ) : K) ↔ Even a := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => (g ^ a).ne_zero (by simpa [h0] using hr)
        obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 r hr0)
        have heq : g ^ a = g ^ (2 * b) := by
          ext
          rw [hr, mul_comm 2 b, pow_mul, pow_two]
          simpa using congrArg (fun u : Kˣ => (u : K) * (u : K)) hb.symm
        have hdiff : g ^ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub, zpow_natCast, zpow_natCast, heq, mul_inv_cancel]
        have hdvd : (orderOf g : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        have h2dvd : (2 : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          dvd_trans (by exact_mod_cast (dvd_trans (by decide : 2 ∣ 4) (hord ▸ h4))) hdvd
        push_cast at h2dvd
        rw [Nat.even_iff]; omega
      · rintro ⟨b, hb⟩
        refine ⟨((g ^ b : Kˣ) : K), ?_⟩
        rw [hb, pow_add]; rfl
    have hgx_ne : ((g ^ a : Kˣ) : K) ≠ 0 := (g ^ a).ne_zero
    simp only [eta, hgx_ne, ↓reduceIte]
    by_cases hev : Even a
    · rw [if_pos (hsq_iff.mpr hev)]
      obtain ⟨b, rfl⟩ := hev
      have : (iG ^ (b + b)) ^ 2 = (iG ^ 4) ^ b := by ring
      rw [this, iG_pow_four, one_pow]; simp
    · rw [if_neg (mt hsq_iff.mp hev)]
      have hodd : a % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      have ha_eq : a = 2 * (a / 2) + 1 := by omega
      rw [ha_eq]
      have : (iG ^ (2 * (a / 2) + 1)) ^ 2 = (iG ^ 4) ^ (a / 2) * iG ^ 2 := by ring
      rw [this, iG_pow_four, one_pow, one_mul, iG_sq]
      simp

private lemma star_qChar_eq_cube {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    (x : K) : star (qChar g hg x) = qChar g hg x ^ 3 := by
  by_cases hx : x = 0
  · simp [hx, qChar_zero]
  · rcases qChar_mem_mu4 g hg h4 hx with h | h | h | h <;> rw [h] <;> ext <;> decide

private lemma qChar_mul_star_of_ne_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    {x : K} (hx : x ≠ 0) : qChar g hg x * star (qChar g hg x) = 1 := by
  rcases qChar_mem_mu4 g hg h4 hx with h | h | h | h <;> rw [h] <;> ext <;> decide

private lemma sum_qChar_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1) :
    ∑ x : K, qChar g hg x = 0 := by
  have hg1 : qChar g hg (g : K) = iG := by simpa using qChar_pow_eq g hg h4 1
  have hshift : (∑ x : K, qChar g hg x) = ∑ x : K, qChar g hg ((g : K) * x) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ (fun _ => rfl)).symm
  have hmul : (∑ x : K, qChar g hg ((g : K) * x)) = iG * ∑ x : K, qChar g hg x := by
    calc
      _ = ∑ x : K, qChar g hg (g : K) * qChar g hg x :=
          Finset.sum_congr rfl fun x _ => qChar_mul g hg h4 _ _
      _ = iG * ∑ x : K, qChar g hg x := by rw [← Finset.mul_sum, hg1]
  have hfac : (1 - iG) * ∑ x : K, qChar g hg x = 0 := by
    have heq : ∑ x : K, qChar g hg x = iG * ∑ x : K, qChar g hg x := hshift.trans hmul
    linear_combination heq
  have hne : (1 - iG : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    simp [iG] at this
  exact (mul_eq_zero.mp hfac).resolve_left hne

private lemma sum_qChar_cube_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1) :
    ∑ x : K, qChar g hg x ^ 3 = 0 := by
  have hstar : (∑ x : K, qChar g hg x ^ 3) = star (∑ x : K, qChar g hg x) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun x _ => (star_qChar_eq_cube g hg h4 x).symm
  rw [hstar, sum_qChar_eq_zero g hg h4, star_zero]

private lemma card_qChar_fiber {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h4 : 4 ∣ Fintype.card K - 1)
    {ζ : GaussianInt} (hζ : ζ = 1 ∨ ζ = iG ∨ ζ = -1 ∨ ζ = -iG) :
    4 * ((Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧ qChar g hg A = ζ)).card =
      Fintype.card K - 1 := by
  set fib : GaussianInt → Finset K := fun w =>
    (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧ qChar g hg A = w)
  have hshift_card : ∀ w : GaussianInt, (fib w).card = (fib (iG * w)).card := by
    intro w
    refine Finset.card_bij (fun A _ => (g : K) * A) ?_ ?_ ?_
    · intro A hA
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      refine ⟨mul_ne_zero g.ne_zero hA.1, ?_⟩
      rw [qChar_mul g hg h4, hA.2]
      have hg1 : qChar g hg (g : K) = iG := by simpa using qChar_pow_eq g hg h4 1
      rw [hg1]
    · intro A1 _ A2 _ h
      exact mul_left_cancel₀ g.ne_zero h
    · intro B hB
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨(g : K)⁻¹ * B, ?_, mul_inv_cancel_left₀ g.ne_zero B⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero (inv_ne_zero g.ne_zero) hB.1, ?_⟩
      have hmul := qChar_mul g hg h4 (g : K) ((g : K)⁻¹ * B)
      rw [mul_inv_cancel_left₀ g.ne_zero, hB.2] at hmul
      have hg1 : qChar g hg (g : K) = iG := by simpa using qChar_pow_eq g hg h4 1
      rw [hg1] at hmul
      have hinv := congrArg (-iG * ·) hmul
      have hi : (-iG) * iG = 1 := by ext <;> decide
      simpa [← mul_assoc, hi] using hinv.symm
  have hc1 : (fib 1).card = (fib iG).card := by simpa using hshift_card 1
  have hc2 : (fib iG).card = (fib (-1)).card := by
    have : iG * iG = -1 := by ext <;> decide
    simpa [this] using hshift_card iG
  have hc3 : (fib (-1)).card = (fib (-iG)).card := by
    have : iG * (-1) = -iG := by ext <;> decide
    simpa [this] using hshift_card (-1)
  have hunion : ((fib 1 ∪ fib iG) ∪ (fib (-1) ∪ fib (-iG))) = (Finset.univ : Finset K).erase 0 := by
    ext A
    simp only [fib, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | (⟨hA, _⟩ | ⟨hA, _⟩)) <;> exact hA
    · intro hA
      rcases qChar_mem_mu4 g hg h4 hA with h | h | h | h
      · left; left; exact ⟨hA, h⟩
      · left; right; exact ⟨hA, h⟩
      · right; left; exact ⟨hA, h⟩
      · right; right; exact ⟨hA, h⟩
  have hdisj : ∀ w1 w2 : GaussianInt, w1 ≠ w2 → Disjoint (fib w1) (fib w2) := by
    intro w1 w2 hne
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hne1i : (1 : GaussianInt) ≠ iG := by intro h; exact absurd (congrArg Zsqrtd.re h) (by decide)
  have hne1m1 : (1 : GaussianInt) ≠ -1 := by intro h; exact absurd (congrArg Zsqrtd.re h) (by decide)
  have hne1mi : (1 : GaussianInt) ≠ -iG := by intro h; exact absurd (congrArg Zsqrtd.re h) (by decide)
  have hneim1 : iG ≠ -1 := by intro h; exact absurd (congrArg Zsqrtd.re h) (by decide)
  have hneimi : iG ≠ -iG := by intro h; exact absurd (congrArg Zsqrtd.im h) (by decide)
  have hnem1mi : (-1 : GaussianInt) ≠ -iG := by intro h; exact absurd (congrArg Zsqrtd.re h) (by decide)
  have htot : (fib 1).card + (fib iG).card + ((fib (-1)).card + (fib (-iG)).card) =
      Fintype.card K - 1 := by
    rw [← Finset.card_union_of_disjoint (hdisj 1 iG hne1i),
      ← Finset.card_union_of_disjoint (hdisj (-1) (-iG) hnem1mi),
      ← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hdisj 1 (-1) hne1m1, hdisj 1 (-iG) hne1mi⟩,
          ⟨hdisj iG (-1) hneim1, hdisj iG (-iG) hneimi⟩⟩),
      hunion, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rcases hζ with rfl | rfl | rfl | rfl <;> (dsimp [fib] at *; omega)

private noncomputable def jacobiJ {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) : GaussianInt :=
  ∑ v : K, qChar g hg v * (eta (1 - v) : GaussianInt)

private lemma wTrace_A0_via_jacobi {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h4 : 4 ∣ Fintype.card K - 1) {A : K} (hA : A ≠ 0) :
    (Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) =
      -2 * (qChar g hg (-1) * qChar g hg A ^ 3 * jacobiJ g hg).re := by
  rw [trace_A0_eq_neg_sum_eta h2 A]
  set S : GaussianInt := ∑ x : K, (eta (x ^ 3 + A * x) : GaussianInt)
  have hS_re : S.re = ∑ x : K, eta (x ^ 3 + A * x) := by
    dsimp [S]
    rw [← Int.cast_sum]
    rfl
  have hS_eq : S = qChar g hg (-1) * qChar g hg A ^ 3 * jacobiJ g hg +
      star (qChar g hg (-1) * qChar g hg A ^ 3 * jacobiJ g hg) := by
    have hstep1 : S = ∑ x : K, qChar g hg (x ^ 2) * (eta (x ^ 2 + A) : GaussianInt) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hfac : x ^ 3 + A * x = x * (x ^ 2 + A) := by ring
      rw [hfac, eta_mul]
      push_cast
      rw [← qChar_sq_eq_eta g hg h4 x, sq, ← qChar_mul g hg h4 x x, ← sq]
    have hstep2 : (∑ x : K, qChar g hg (x ^ 2) * (eta (x ^ 2 + A) : GaussianInt)) =
        ∑ u : K, ((1 + eta u : ℤ) : GaussianInt) * (qChar g hg u * (eta (u + A) : GaussianInt)) := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset K) (fun x : K => x ^ 2)
        (fun x : K => qChar g hg (x ^ 2) * (eta (x ^ 2 + A) : GaussianInt))
      rw [← hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hconst : (∑ x ∈ (Finset.univ : Finset K).filter (fun x : K => x ^ 2 = u),
          qChar g hg (x ^ 2) * (eta (x ^ 2 + A) : GaussianInt)) =
          ∑ _x ∈ (Finset.univ : Finset K).filter (fun x : K => x ^ 2 = u),
            qChar g hg u * (eta (u + A) : GaussianInt) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_u := sq_sol_count_eq_one_add_eta h2 u
      have hcast : (((Finset.univ : Finset K).filter (fun x : K => x ^ 2 = u)).card : GaussianInt) =
          ((1 + eta u : ℤ) : GaussianInt) := by
        rw [← Int.cast_natCast, hcard_u]
      rw [hcast]
    have hstep3 : (∑ u : K, ((1 + eta u : ℤ) : GaussianInt) *
          (qChar g hg u * (eta (u + A) : GaussianInt))) =
        (∑ u : K, qChar g hg u * (eta (u + A) : GaussianInt)) +
        star (∑ u : K, qChar g hg u * (eta (u + A) : GaussianInt)) := by
      rw [star_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul', star_intCast, star_qChar_eq_cube g hg h4 u]
      have hq : (eta u : GaussianInt) * qChar g hg u = qChar g hg u ^ 3 := by
        rw [← qChar_sq_eq_eta g hg h4 u]; ring
      push_cast
      linear_combination hq * (eta (u + A) : GaussianInt)
    have hstep4 : (∑ u : K, qChar g hg u * (eta (u + A) : GaussianInt)) =
        qChar g hg (-1) * qChar g hg A ^ 3 * jacobiJ g hg := by
      have hre : (∑ u : K, qChar g hg u * (eta (u + A) : GaussianInt)) =
          ∑ v : K, qChar g hg ((-A) * v) * (eta ((-A) * v + A) : GaussianInt) :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ (-A) (neg_ne_zero.mpr hA)) _ _ (fun _ => rfl)).symm
      rw [hre, jacobiJ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : (-A) * v + A = A * (1 - v) := by ring
      have h2' : (-A) * v = (-1) * A * v := by ring
      rw [h1, h2', eta_mul, qChar_mul g hg h4, qChar_mul g hg h4]
      push_cast
      rw [← qChar_sq_eq_eta g hg h4 A]
      ring
    rw [hstep1, hstep2, hstep3, hstep4]
  have hadd_star : ∀ z : GaussianInt, (z + star z).re = 2 * z.re := by
    intro ⟨a, b⟩; simp [two_mul]
  rw [← hS_re, hS_eq, hadd_star]
  ring

private lemma jacobiJ_norm {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h4 : 4 ∣ Fintype.card K - 1) :
    (jacobiJ g hg).norm = (Fintype.card K : ℤ) := by
  have hprod : jacobiJ g hg * star (jacobiJ g hg) = (Fintype.card K : GaussianInt) := by
    unfold jacobiJ
    rw [star_sum, Finset.sum_mul_sum]
    have hterm :
        (∑ u : K, ∑ v : K,
          (qChar g hg u * (eta (1 - u) : GaussianInt)) *
            star (qChar g hg v * (eta (1 - v) : GaussianInt))) =
        ∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ u : K,
          qChar g hg u * star (qChar g hg v) * ((eta ((1 - u) * (1 - v)) : ℤ) : GaussianInt) := by
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      have hzero : (∑ u : K, (qChar g hg u * (eta (1 - u) : GaussianInt)) *
          star (qChar g hg 0 * (eta ((1 : K) - 0) : GaussianInt))) = 0 := by
        simp [qChar_zero]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul', star_intCast, eta_mul]
      push_cast
      ring
    rw [hterm]
    have hre :
        (∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ u : K,
          qChar g hg u * star (qChar g hg v) * ((eta ((1 - u) * (1 - v)) : ℤ) : GaussianInt)) =
        ∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ w : K,
          qChar g hg w * ((eta ((1 - w * v) * (1 - v)) : ℤ) : GaussianInt) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [← Fintype.sum_equiv (Equiv.mulRight₀ v hv0) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.mulRight₀_apply]
      rw [qChar_mul g hg h4 w v, mul_assoc (qChar g hg w), qChar_mul_star_of_ne_zero g hg h4 hv0,
        mul_one]
    rw [hre, Finset.sum_comm]
    have hinner : ∀ w : K,
        (∑ v ∈ (Finset.univ : Finset K).erase 0,
          qChar g hg w * ((eta ((1 - w * v) * (1 - v)) : ℤ) : GaussianInt)) =
        if w = 0 then 0
        else if w = 1 then (Fintype.card K : GaussianInt) - 2
        else -qChar g hg w ^ 3 - qChar g hg w := by
      intro w
      rw [← Finset.mul_sum]
      by_cases hw0 : w = 0
      · simp [hw0, qChar_zero]
      · rw [if_neg hw0]
        by_cases hw1 : w = 1
        · rw [if_pos hw1, hw1, qChar_one g hg h4, one_mul]
          have h1mem : (1 : K) ∈ (Finset.univ : Finset K).erase 0 :=
            Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          have ht1 : (eta ((1 - (1 : K) * 1) * (1 - 1)) : GaussianInt) = 0 := by
            simp [eta_zero]
          rw [ht1, zero_add]
          have hall1 : (∑ v ∈ ((Finset.univ : Finset K).erase 0).erase 1,
              (eta ((1 - 1 * v) * (1 - v)) : GaussianInt)) =
              ∑ _v ∈ ((Finset.univ : Finset K).erase 0).erase 1, (1 : GaussianInt) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
            have h1v : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
            have hsq : (1 - 1 * v) * (1 - v) = (1 - v) ^ 2 := by ring
            rw [hsq, eta_sq_of_ne_zero h1v]
            simp
          rw [hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard2 : (((Finset.univ : Finset K).erase 0).erase 1).card + 2 = Fintype.card K := by
            rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ]
            have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
            omega
          have hcast : ((((Finset.univ : Finset K).erase 0).erase 1).card : GaussianInt) + 2 =
              (Fintype.card K : GaussianInt) := by exact_mod_cast hcard2
          linear_combination hcast
        · rw [if_neg hw1]
          have hfull : (∑ v : K, eta ((1 - w * v) * (1 - v))) = -eta w := by
            have hsh : (∑ v : K, eta ((1 - w * v) * (1 - v))) =
                ∑ t : K, eta ((1 - w * (1 + t)) * (1 - (1 + t))) :=
              (Fintype.sum_equiv (Equiv.addLeft (1 : K)) _ _ (fun _ => rfl)).symm
            rw [hsh, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
            have ht0 : eta ((1 - w * (1 + 0)) * (1 - (1 + 0))) = 0 := by simp [eta_zero]
            rw [ht0, zero_add]
            have hrew : (∑ t ∈ (Finset.univ : Finset K).erase 0,
                eta ((1 - w * (1 + t)) * (1 - (1 + t)))) =
                ∑ t ∈ (Finset.univ : Finset K).erase 0, eta (w + (w - 1) * t⁻¹) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht0' : t ≠ 0 := (Finset.mem_erase.mp ht).1
              have hfac : (1 - w * (1 + t)) * (1 - (1 + t)) = t ^ 2 * (w + (w - 1) * t⁻¹) := by
                field_simp [ht0']
                ring
              rw [hfac, eta_mul, eta_sq_of_ne_zero ht0', one_mul]
            rw [hrew]
            have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
            have hbij : (∑ t ∈ (Finset.univ : Finset K).erase 0, eta (w + (w - 1) * t⁻¹)) =
                ∑ s ∈ (Finset.univ : Finset K).erase w, eta s := by
              refine Finset.sum_bij (fun t _ => w + (w - 1) * t⁻¹) ?_ ?_ ?_ ?_
              · intro t ht
                have ht0' : t ≠ 0 := (Finset.mem_erase.mp ht).1
                rw [Finset.mem_erase]
                refine ⟨?_, Finset.mem_univ _⟩
                intro heq
                have : (w - 1) * t⁻¹ = 0 := by linear_combination heq
                exact mul_ne_zero hw1' (inv_ne_zero ht0') this
              · intro t1 ht1 t2 ht2 heq
                have h1' : (w - 1) * t1⁻¹ = (w - 1) * t2⁻¹ := by linear_combination heq
                have h2' : t1⁻¹ = t2⁻¹ := mul_left_cancel₀ hw1' h1'
                exact inv_injective h2'
              · intro s hs
                have hsw : s ≠ w := (Finset.mem_erase.mp hs).1
                have hsw' : s - w ≠ 0 := sub_ne_zero.mpr hsw
                refine ⟨(w - 1) / (s - w), ?_, ?_⟩
                · rw [Finset.mem_erase]
                  exact ⟨div_ne_zero hw1' hsw', Finset.mem_univ _⟩
                · field_simp [hw1', hsw']
                  ring
              · intro _ _; rfl
            rw [hbij]
            have htot := sum_eta_eq_zero h2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
            omega
          have hsub0 : (∑ v ∈ (Finset.univ : Finset K).erase 0,
              eta ((1 - w * v) * (1 - v))) = -eta w - 1 := by
            have := Finset.add_sum_erase (Finset.univ : Finset K)
              (fun v => eta ((1 - w * v) * (1 - v))) (Finset.mem_univ 0)
            have h0 : eta ((1 - w * 0) * (1 - 0)) = 1 := by simp [eta_one]
            rw [h0, hfull] at this
            omega
          have hcast : (∑ v ∈ (Finset.univ : Finset K).erase 0,
              (eta ((1 - w * v) * (1 - v)) : GaussianInt)) =
              -(eta w : GaussianInt) - 1 := by
            have : (∑ v ∈ (Finset.univ : Finset K).erase 0,
                (eta ((1 - w * v) * (1 - v)) : GaussianInt)) =
                ((∑ v ∈ (Finset.univ : Finset K).erase 0,
                  eta ((1 - w * v) * (1 - v)) : ℤ) : GaussianInt) := by
              push_cast; rfl
            rw [this, hsub0]
            push_cast
            rfl
          rw [hcast, ← qChar_sq_eq_eta g hg h4 w]
          ring
    rw [Finset.sum_congr rfl fun w _ => hinner w]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    rw [if_pos rfl, zero_add]
    have h1mem : (1 : K) ∈ (Finset.univ : Finset K).erase 0 :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    rw [if_neg one_ne_zero, if_pos rfl]
    have hrest : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1,
        if w = 0 then (0 : GaussianInt)
        else if w = 1 then (Fintype.card K : GaussianInt) - 2
        else -qChar g hg w ^ 3 - qChar g hg w) =
        ∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1, (-qChar g hg w ^ 3 - qChar g hg w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [if_neg hw0, if_neg hw1]
    rw [hrest]
    have hsum1 : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1, qChar g hg w) = -1 := by
      have htot := sum_qChar_eq_zero g hg h4
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), qChar_zero, zero_add,
        ← Finset.add_sum_erase _ _ h1mem, qChar_one g hg h4] at htot
      linear_combination htot
    have hsum3 : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1, qChar g hg w ^ 3) = -1 := by
      have htot := sum_qChar_cube_eq_zero g hg h4
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), qChar_zero,
        zero_pow (by decide), zero_add, ← Finset.add_sum_erase _ _ h1mem,
        qChar_one g hg h4, one_pow] at htot
      linear_combination htot
    have hsub : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1,
        (-qChar g hg w ^ 3 - qChar g hg w)) = 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum3, hsum1]
      ring
    rw [hsub]
    ring
  have hnorm : jacobiJ g hg * star (jacobiJ g hg) = ((jacobiJ g hg).norm : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj]
  have heq : ((jacobiJ g hg).norm : GaussianInt) = (Fintype.card K : GaussianInt) :=
    hnorm.symm.trans hprod
  have := congrArg Zsqrtd.re heq
  simpa using this

end QuarticChar

section HasseModP

private lemma eta_cast_eq_pow {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (c : K) :
    (eta c : K) = c ^ ((Fintype.card K - 1) / 2) := by
  have heven : 2 ∣ Fintype.card K - 1 := by
    have hne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
    set neg1 : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
    have hord2 : orderOf neg1 = 2 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by ext; simp [neg1], fun m hm2 hm0 => ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      intro h1
      exact hne1 (by simpa [neg1] using congrArg Units.val h1)
    have hdvd : 2 ∣ Fintype.card Kˣ := hord2 ▸ orderOf_dvd_card
    rwa [Fintype.card_units] at hdvd
  set h : ℕ := (Fintype.card K - 1) / 2
  have hh2 : 2 * h = Fintype.card K - 1 := Nat.mul_div_cancel' heven
  have hh_pos : 0 < h := by
    have hge3 : 3 ≤ Fintype.card K := by
      have h01 : (0 : K) ≠ 1 := zero_ne_one
      have h0m1 : (0 : K) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
      have h1m1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
      have hsub : ({0, 1, -1} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
      have hcard3 : ({0, 1, -1} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h0m1]),
          Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      rw [hcard3, Finset.card_univ] at this
      exact this
    omega
  by_cases hc : c = 0
  · subst hc
    rw [eta_zero, Int.cast_zero, zero_pow hh_pos.ne']
  · have hcyc : IsCyclic Kˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Fintype.card K - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hg_h : ((g ^ h : Kˣ) : K) = -1 := by
      have hsq : ((g ^ h : Kˣ) : K) ^ 2 = 1 := by
        have : (g ^ h) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, hh2, ← hord, pow_orderOf_eq_one]
        simpa using congrArg Units.val this
      have hne1 : ((g ^ h : Kˣ) : K) ≠ 1 := by
        intro h1
        have hgu : g ^ h = 1 := Units.ext h1
        have hdvd := orderOf_dvd_of_pow_eq_one hgu
        have := Nat.le_of_dvd hh_pos hdvd
        omega
      have hfac : (((g ^ h : Kˣ) : K) - 1) * (((g ^ h : Kˣ) : K) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · exact absurd (by linear_combination h1) hne1
      · linear_combination h2'
    obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 c hc)
    have hc' : c = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
    have hpow : c ^ h = (-1 : K) ^ a := by
      rw [hc', ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm a h, pow_mul,
        Units.val_pow_eq_pow_val, hg_h]
    have hsq_iff : IsSquare c ↔ Even a := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hc (by simpa [h0] using hr)
        obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 r hr0)
        have heq : g ^ a = g ^ (2 * b) := by
          ext
          rw [← hc', hr, mul_comm 2 b, pow_mul, pow_two]
          simpa using congrArg (fun u : Kˣ => (u : K) * (u : K)) hb.symm
        have hdiff : g ^ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub, zpow_natCast, zpow_natCast, heq, mul_inv_cancel]
        have hdvd : (orderOf g : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        have h2dvd : (2 : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          dvd_trans (by exact_mod_cast (hord ▸ heven)) hdvd
        push_cast at h2dvd
        rw [Nat.even_iff]; omega
      · rintro ⟨b, hb⟩
        refine ⟨((g ^ b : Kˣ) : K), ?_⟩
        rw [hc', hb, pow_add]; rfl
    simp only [eta, hc, ↓reduceIte]
    rw [hpow]
    by_cases hev : Even a
    · rw [if_pos (hsq_iff.mpr hev), hev.neg_one_pow]; simp
    · rw [if_neg (mt hsq_iff.mp hev), (Nat.not_even_iff_odd.mp hev).neg_one_pow]; simp

private lemma sum_pow_finite_field {K : Type} [Field K] [Fintype K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hcard : Fintype.card K = p ^ (m + 1)) (k : ℕ) :
    (∑ x : K, x ^ k) = if 0 < k ∧ (Fintype.card K - 1) ∣ k then (-1 : K) else 0 := by
  have hcard_zero : (Fintype.card K : K) = 0 := by
    rw [hcard, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero m)]
  by_cases hk0 : k = 0
  · subst hk0
    simp [hcard_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hdvd : (Fintype.card K - 1) ∣ k
    · rw [if_pos ⟨hk_pos, hdvd⟩]
      have hsum : (∑ x : K, x ^ k) = ∑ x ∈ (Finset.univ : Finset K).erase 0, (1 : K) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow hk0, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        obtain ⟨r, hr⟩ := hdvd
        rw [hr, pow_mul]
        have hu : (Units.mk0 x hx0) ^ (Fintype.card K - 1) = 1 := by
          rw [← Fintype.card_units]
          exact pow_card_eq_one
        have : x ^ (Fintype.card K - 1) = 1 := by
          simpa using congrArg Units.val hu
        rw [this, one_pow]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
      rw [Nat.cast_sub h1, hcard_zero, Nat.cast_one, zero_sub]
    · rw [if_neg (fun h => hdvd h.2)]
      have hcyc : IsCyclic Kˣ := inferInstance
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hord : orderOf g = Fintype.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hgk_ne : ((g : K) ^ k) ≠ 1 := by
        intro h1
        have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
        exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one hgu)
      have hshift : (∑ x : K, x ^ k) = ∑ x : K, ((g : K) * x) ^ k :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ (fun _ => rfl)).symm
      have hmul : (∑ x : K, ((g : K) * x) ^ k) = (g : K) ^ k * ∑ x : K, x ^ k := by
        calc
          _ = ∑ x : K, (g : K) ^ k * x ^ k := Finset.sum_congr rfl fun x _ => mul_pow _ _ _
          _ = (g : K) ^ k * ∑ x : K, x ^ k := (Finset.mul_sum _ _ _).symm
      have hfac : ((g : K) ^ k - 1) * ∑ x : K, x ^ k = 0 := by
        linear_combination hmul.symm.trans hshift.symm
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgk_ne)

private lemma sum_eval_eq_neg_coeff {K : Type} [Field K] [Fintype K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hcard : Fintype.card K = p ^ (m + 1))
    (P : K[X]) (hdeg : P.natDegree < 2 * (Fintype.card K - 1)) :
    (∑ x : K, P.eval x) = -P.coeff (Fintype.card K - 1) := by
  have h1 : (∑ x : K, P.eval x) =
      ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), P.coeff k * ∑ x : K, x ^ k := by
    have heval : ∀ x : K, P.eval x =
        ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), P.coeff k * x ^ k := by
      intro x
      rw [Polynomial.eval_eq_sum_range' hdeg]
    calc
      _ = ∑ x : K, ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), P.coeff k * x ^ k :=
          Finset.sum_congr rfl fun x _ => heval x
      _ = ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), ∑ x : K, P.coeff k * x ^ k :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hq_pos : 0 < Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := by
      rw [hcard]
      exact le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    omega
  rw [Finset.sum_eq_single (Fintype.card K - 1)]
  · rw [sum_pow_finite_field hp hcard, if_pos ⟨hq_pos, dvd_refl _⟩]
    ring
  · intro k hk hkne
    rw [sum_pow_finite_field hp hcard]
    have hnot : ¬ (0 < k ∧ (Fintype.card K - 1) ∣ k) := by
      rintro ⟨hk0, ⟨r, hr⟩⟩
      have hklt : k < 2 * (Fintype.card K - 1) := Finset.mem_range.mp hk
      have hr1 : r = 1 := by nlinarith
      exact hkne (by rw [hr, hr1, mul_one])
    rw [if_neg hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly_coeff_p_sub_one_base {K : Type} [Field K]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    (((X ^ 3 + X : K[X]) ^ ((p - 1) / 2)).coeff (p - 1)) ≠ 0 := by
  set n : ℕ := (p - 1) / 2
  set k : ℕ := (p - 1) / 4
  have hn : 2 * n = p - 1 := by omega
  have hk : 2 * k = n := by omega
  have hfac : (X ^ 3 + X : K[X]) ^ n = X ^ n * (X ^ 2 + 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hfac, ← hn]
  have hcoeff : (X ^ n * (X ^ 2 + 1 : K[X]) ^ n).coeff (2 * n) =
      ((X ^ 2 + 1 : K[X]) ^ n).coeff n := by
    have : 2 * n = n + n := by omega
    rw [this, Polynomial.coeff_X_pow_mul]
  rw [hcoeff]
  have hbin : ((X ^ 2 + 1 : K[X]) ^ n) =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : K) • (X ^ (2 * j) : K[X])) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, Polynomial.smul_eq_C_mul, mul_comm, Polynomial.C_eq_natCast]
  rw [hbin, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_smul, smul_eq_mul, hk, Polynomial.coeff_X_pow_self, mul_one]
    intro h0
    have hdvd : p ∣ n.choose k := (CharP.cast_eq_zero_iff K p (n.choose k)).mp h0
    have hcop : p.Coprime (n.choose k) := hp.coprime_choose_of_lt (by omega) (by omega)
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl p) hdvd
      rwa [hcop] at this
    exact hp.not_dvd_one h1
  · intro j _ hjk
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly_coeff_base_support {K : Type} [Field K] (p d : ℕ) (hp : 5 ≤ p)
    (hsupp : (((X ^ 3 + X : K[X]) ^ ((p - 1) / 2)).coeff d) ≠ 0) :
    (p - 1) / 2 ≤ d ∧ d ≤ 3 * ((p - 1) / 2) := by
  set n : ℕ := (p - 1) / 2
  have hfac : (X ^ 3 + X : K[X]) ^ n = X ^ n * (X ^ 2 + 1) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [hfac] at hsupp
  constructor
  · by_contra hlt
    push Not at hlt
    exact hsupp (by rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hlt)])
  · by_contra hgt
    push Not at hgt
    have hdeg_le : (X ^ n * (X ^ 2 + 1 : K[X]) ^ n).natDegree ≤ 3 * n := by
      calc
        (X ^ n * (X ^ 2 + 1 : K[X]) ^ n).natDegree
            ≤ (X ^ n : K[X]).natDegree + ((X ^ 2 + 1 : K[X]) ^ n).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ n + n * (X ^ 2 + 1 : K[X]).natDegree := by
          gcongr
          · exact Polynomial.natDegree_X_pow_le n
          · exact Polynomial.natDegree_pow_le
        _ ≤ n + n * 2 := by
          gcongr
          calc (X ^ 2 + 1 : K[X]).natDegree
              ≤ max (X ^ 2 : K[X]).natDegree (1 : K[X]).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ 2 := by simp [Polynomial.natDegree_X_pow_le]
        _ = 3 * n := by ring
    exact hsupp (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hgt))

private lemma poly_coeff_q_sub_one_ne_zero {K : Type} [Field K]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp4 : p % 4 = 1) :
    ∀ m : ℕ, (((X ^ 3 + X : K[X]) ^ ((p ^ (m + 1) - 1) / 2)).coeff (p ^ (m + 1) - 1)) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    simpa using poly_coeff_p_sub_one_base (K := K) hp hp4
  | succ k ih =>
    have hp_odd : p % 2 = 1 := by omega
    have hpow_odd : ∀ r : ℕ, p ^ r % 2 = 1 := fun r =>
      Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
    have hpow_pos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpow_pos2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    have hmul_eq : p ^ (k + 2) - 1 = (p - 1) + p * (p ^ (k + 1) - 1) := by
      zify [hpow_pos2, hp.pos, hpow_pos]
      ring
    have hexp : (p ^ (k + 2) - 1) / 2 = (p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2) := by
      have h1 : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' (by omega)
      have h2 : 2 * ((p ^ (k + 1) - 1) / 2) = p ^ (k + 1) - 1 :=
        Nat.mul_div_cancel' (by have := hpow_odd (k + 1); omega)
      have h3 : 2 * ((p ^ (k + 2) - 1) / 2) = p ^ (k + 2) - 1 :=
        Nat.mul_div_cancel' (by have := hpow_odd (k + 2); omega)
      have h2eq : 2 * ((p ^ (k + 2) - 1) / 2) = 2 * ((p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2)) := by
        calc 2 * ((p ^ (k + 2) - 1) / 2) = p ^ (k + 2) - 1 := h3
          _ = (p - 1) + p * (p ^ (k + 1) - 1) := hmul_eq
          _ = 2 * ((p - 1) / 2) + p * (2 * ((p ^ (k + 1) - 1) / 2)) := by rw [h1, h2]
          _ = 2 * ((p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2)) := by ring
      omega
    set F0 : K[X] := (X ^ 3 + X : K[X]) ^ ((p - 1) / 2)
    set Fk : K[X] := (X ^ 3 + X : K[X]) ^ ((p ^ (k + 1) - 1) / 2)
    have hsplit : (X ^ 3 + X : K[X]) ^ ((p ^ (k + 2) - 1) / 2) = F0 * Fk ^ p := by
      rw [hexp, pow_add, pow_mul']
    rw [hsplit, Polynomial.coeff_mul]
    have hFkp_coeff : ∀ r : ℕ, (Fk ^ p).coeff r =
        if p ∣ r then (Fk.coeff (r / p)) ^ p else 0 := by
      have : Fact p.Prime := ⟨hp⟩
      intro r
      rw [← Polynomial.map_frobenius_expand (R := K) (p := p) Fk, Polynomial.coeff_map,
        Polynomial.coeff_expand hp.pos]
      split_ifs
      · rfl
      · simp
    rw [Finset.sum_eq_single (p - 1, p * (p ^ (k + 1) - 1))]
    · rw [hFkp_coeff, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
      exact mul_ne_zero (poly_coeff_p_sub_one_base (K := K) hp hp4) (pow_ne_zero p ih)
    · intro ⟨d, r⟩ hdr hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hdr
      change d + r = p ^ (k + 2) - 1 at hdr
      rw [hFkp_coeff]
      by_cases hr : p ∣ r
      · rw [if_pos hr]
        by_cases hFd : F0.coeff d = 0
        · rw [hFd, zero_mul]
        · exfalso
          have hsupp := poly_coeff_base_support p d hp5 hFd
          obtain ⟨q, rfl⟩ := hr
          have hpdvd : p ∣ d + 1 := by
            have htot : d + p * q + 1 = p ^ (k + 2) := by omega
            have h1 : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
            rw [← htot] at h1
            have : d + p * q + 1 = (d + 1) + p * q := by omega
            rw [this] at h1
            exact (Nat.dvd_add_left (dvd_mul_right p q)).mp h1
          have hd_eq : d = p - 1 := by
            obtain ⟨c, hc⟩ := hpdvd
            have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; omega
            have hcle : c ≤ 1 := by
              by_contra hgt
              have h2c : 2 ≤ c := by omega
              have : 2 * p ≤ p * c := by nlinarith
              omega
            have hc1 : c = 1 := by omega
            rw [hc1, mul_one] at hc
            omega
          apply hne
          refine Prod.ext hd_eq ?_
          omega
      · rw [if_neg hr, mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hmul_eq.symm) hnot

private lemma not_dvd_trace_one_of_mod_four_eq_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp4 : p % 4 = 1)
    (hcard : Fintype.card K = p ^ (m + 1)) :
    ¬ ((p : ℤ) ∣
      ((Fintype.card K : ℤ) -
        (((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (1 : K) * xy.1)).card : ℤ))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  intro hdvd
  have hcast0 : ((((Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (1 : K) * xy.1)).card : ℤ)) : ℤ) : K) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  rw [trace_A0_eq_neg_sum_eta h2 1] at hcast0
  have hsum0 : (∑ x : K, (eta (x ^ 3 + 1 * x) : K)) = 0 := by
    have : ((- ∑ x : K, eta (x ^ 3 + 1 * x) : ℤ) : K) =
        - ∑ x : K, (eta (x ^ 3 + 1 * x) : K) := by
      push_cast; rfl
    rw [this] at hcast0
    exact neg_eq_zero.mp hcast0
  set P : K[X] := (X ^ 3 + X : K[X]) ^ ((Fintype.card K - 1) / 2)
  have heval : (∑ x : K, P.eval x) = 0 := by
    rw [← hsum0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eta_cast_eq_pow h2]
    simp [P]
  have hdeg : P.natDegree < 2 * (Fintype.card K - 1) := by
    have hq_ge5 : 5 ≤ Fintype.card K := by
      rw [hcard]
      exact le_trans hp5 (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    have hle : P.natDegree ≤ ((Fintype.card K - 1) / 2) * 3 := by
      calc P.natDegree ≤ ((Fintype.card K - 1) / 2) * (X ^ 3 + X : K[X]).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ ((Fintype.card K - 1) / 2) * 3 := by
            gcongr
            calc (X ^ 3 + X : K[X]).natDegree
                ≤ max (X ^ 3 : K[X]).natDegree (X : K[X]).natDegree := Polynomial.natDegree_add_le _ _
              _ ≤ 3 := by simp [Polynomial.natDegree_X_pow_le]
    omega
  rw [sum_eval_eq_neg_coeff hp hcard P hdeg] at heval
  have hc0 : P.coeff (Fintype.card K - 1) = 0 := neg_eq_zero.mp heval
  dsimp [P] at hc0
  rw [hcard] at hc0
  exact poly_coeff_q_sub_one_ne_zero (K := K) hp hp5 hp4 m hc0

end HasseModP

section GaussianUFD

private lemma prime_dvd_re_im_of_mod_four_eq_three {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    {a b : ℤ} (hdvd : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    have : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa using this
  by_cases hb : (b : ZMod p) = 0
  · have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
    rw [hb, zero_pow (by decide), add_zero] at h0
    have ha : (a : ZMod p) = 0 := sq_eq_zero_iff.mp h0
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, hpb⟩
  · exfalso
    have hsq : ((a : ZMod p) / (b : ZMod p)) ^ 2 = -1 := by
      field_simp [hb]
      linear_combination h0
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h2'
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2')
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hnot : ¬ IsSquare (-1 : ZMod p) :=
      not_isSquare_neg_one_of_not_dvd_four h2 (by rw [ZMod.card]; omega)
    exact hnot ⟨(a : ZMod p) / (b : ZMod p), by rw [← sq, hsq]⟩

private lemma gaussian_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = iG ∨ u = -1 ∨ u = -iG := by
  have hnorm : u.norm = 1 := by
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    have hnn := GaussianInt.norm_nonneg u
    omega
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm] using hnorm
  have hre_bd : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
  have him_bd : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
  have hre : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by omega
  have him : u.im = 0 ∨ u.im = 1 ∨ u.im = -1 := by omega
  rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
  · exfalso; nlinarith
  · right; left; ext <;> simp [iG, h1, h2]
  · right; right; right; ext <;> simp [iG, h1, h2]
  · left; ext <;> simp [h1, h2]
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; left; ext <;> simp [h1, h2]
  · exfalso; nlinarith
  · exfalso; nlinarith

private lemma gaussian_prime_of_norm_prime {p : ℕ} (hp : Nat.Prime p) {π : GaussianInt}
    (hπ : π.norm = (p : ℤ)) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have : π.norm = 1 := by
      have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
      have hnn := GaussianInt.norm_nonneg π
      omega
    have := hp.one_lt
    omega
  · intro a b hab
    have hmul : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hπ]
    have ha_nn : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb_nn : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      zify
      rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn, hmul]
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hnat.symm⟩ with h1 | hp'
    · left; exact Zsqrtd.norm_eq_one_iff.mp h1
    · right
      have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
      exact Zsqrtd.norm_eq_one_iff.mp hb1

private lemma gaussian_norm_pow (x : GaussianInt) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma prime_pow_dvd_of_not_dvd_left {R : Type*} [CommRing R] [IsDomain R]
    {ϖ x y : R} (hϖ : Prime ϖ) (hnot : ¬ ϖ ∣ x) :
    ∀ k : ℕ, ϖ ^ k ∣ x * y → ϖ ^ k ∣ y := by
  intro k
  induction k generalizing y with
  | zero => intro _; rw [pow_zero]; exact one_dvd y
  | succ k ih =>
    intro h
    have hd1 : ϖ ∣ x * y := dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero k)) h
    have hdy : ϖ ∣ y := (hϖ.dvd_or_dvd hd1).resolve_left hnot
    obtain ⟨y', rfl⟩ := hdy
    have h' : ϖ ^ k ∣ x * y' := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      apply mul_left_cancel₀ hϖ.ne_zero
      calc ϖ * (x * y') = x * (ϖ * y') := by ring
        _ = ϖ ^ (k + 1) * c := hc
        _ = ϖ * (ϖ ^ k * c) := by ring
    rw [pow_succ']
    exact mul_dvd_mul_left ϖ (ih h')

private lemma gaussian_prime_pow_unique {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ)
    {α β : GaussianInt} (hα : α.norm = (p ^ (m + 1) : ℤ)) (hβ : β.norm = (p ^ (m + 1) : ℤ))
    (hα_ndvd : ¬ ((p : GaussianInt) ∣ α)) (hβ_ndvd : ¬ ((p : GaussianInt) ∣ β)) :
    ∃ u : GaussianInt, (u = 1 ∨ u = iG ∨ u = -1 ∨ u = -iG) ∧ (α = u * β ∨ α = u * star β) := by
  have hp_not_irred : ¬ Irreducible (p : GaussianInt) := by
    intro hirr
    have hp_prime : Prime (p : GaussianInt) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hdvd_prod : (p : GaussianInt) ∣ α * star α := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα]
      refine ⟨(p ^ m : GaussianInt), ?_⟩
      push_cast; ring
    rcases hp_prime.dvd_or_dvd hdvd_prod with h1 | h2
    · exact hα_ndvd h1
    · obtain ⟨c, hc⟩ := h2
      apply hα_ndvd
      refine ⟨star c, ?_⟩
      have := congrArg star hc
      simpa using this
  have hp_not_unit : ¬ IsUnit (p : GaussianInt) := by
    intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    have hnn := GaussianInt.norm_nonneg (p : GaussianInt)
    have hnp : (p : GaussianInt).norm = (p : ℤ) * (p : ℤ) := Zsqrtd.norm_natCast p
    have hnp1 : (p : GaussianInt).norm = 1 := by omega
    have : (p : ℤ) * (p : ℤ) = 1 := hnp.symm.trans hnp1
    have := hp.one_lt
    nlinarith
  obtain ⟨π, ρ, hp_eq, hπu, hρu⟩ : ∃ π ρ : GaussianInt, (p : GaussianInt) = π * ρ ∧
      ¬ IsUnit π ∧ ¬ IsUnit ρ := by
    simpa [irreducible_iff, hp_not_unit, not_forall, not_or] using hp_not_irred
  have hπ_norm : π.norm = (p : ℤ) := by
    have hmul : π.norm * ρ.norm = (p : ℤ) * (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hp_eq, Zsqrtd.norm_natCast]
    have hπ_gt : 1 < π.norm := by
      have hnn := GaussianInt.norm_nonneg π
      have hne0 : π.norm ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; nlinarith [hp.pos]
      have hne1 : π.norm ≠ 1 := fun h1 => hπu (Zsqrtd.norm_eq_one_iff.mp (by omega))
      omega
    have hρ_gt : 1 < ρ.norm := by
      have hnn := GaussianInt.norm_nonneg ρ
      have hne0 : ρ.norm ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; nlinarith [hp.pos]
      have hne1 : ρ.norm ≠ 1 := fun h1 => hρu (Zsqrtd.norm_eq_one_iff.mp (by omega))
      omega
    have hnat : π.norm.natAbs * ρ.norm.natAbs = p * p := by
      zify; rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), hmul]
    have hd1 : π.norm.natAbs ∣ p ^ 2 := ⟨ρ.norm.natAbs, by rw [sq, hnat]⟩
    rcases (Nat.dvd_prime_pow hp).mp hd1 with ⟨k, hk2, hk⟩
    interval_cases k
    · exfalso; simp only [pow_zero] at hk; omega
    · simp only [pow_one] at hk; omega
    · exfalso
      simp only [sq] at hk
      rw [hk] at hnat
      have hρ1 : ρ.norm.natAbs = 1 := by nlinarith [hp.pos]
      omega
  have hp_split : (p : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hπ_norm]; simp
  have hπ_prime : Prime π := gaussian_prime_of_norm_prime hp hπ_norm
  have hπs_prime : Prime (star π) := gaussian_prime_of_norm_prime hp (by rw [Zsqrtd.norm_conj, hπ_norm])
  have hnot_assoc : ¬ Associated π (star π) := by
    rintro ⟨u, hu⟩
    rcases gaussian_unit_cases u.isUnit with h1 | h1 | h1 | h1
    · have heq : π = star π := by rw [← hu, h1, mul_one]
      have him : π.im = 0 := by have := congrArg Zsqrtd.im heq; simp at this; omega
      have hsq : π.re * π.re = (p : ℤ) := by
        simpa [Zsqrtd.norm, him] using hπ_norm
      have hd : π.re.natAbs * π.re.natAbs = p := by
        zify; rw [abs_mul_abs_self]; exact hsq
      rcases (Nat.dvd_prime hp).mp ⟨π.re.natAbs, hd.symm⟩ with h | h <;> nlinarith [hp.two_le]
    · have heq : π * iG = star π := by rw [← hu, h1]
      have hre := congrArg Zsqrtd.re heq
      simp [iG] at hre
      have hsq : 2 * (π.im * π.im) = (p : ℤ) := by
        have h := hπ_norm; simp [Zsqrtd.norm] at h; rw [← hre] at h; linarith
      have h2dvd : (2 : ℤ) ∣ (p : ℤ) := ⟨π.im * π.im, hsq.symm⟩
      have : 2 ∣ p := by exact_mod_cast h2dvd
      have := (Nat.dvd_prime hp).mp this
      omega
    · have heq : π * (-1) = star π := by rw [← hu, h1]
      have hre : π.re = 0 := by have := congrArg Zsqrtd.re heq; simp at this; omega
      have hsq : π.im * π.im = (p : ℤ) := by
        simpa [Zsqrtd.norm, hre] using hπ_norm
      have hd : π.im.natAbs * π.im.natAbs = p := by
        zify; rw [abs_mul_abs_self]; exact hsq
      rcases (Nat.dvd_prime hp).mp ⟨π.im.natAbs, hd.symm⟩ with h | h <;> nlinarith [hp.two_le]
    · have heq : π * (-iG) = star π := by rw [← hu, h1]
      have hre := congrArg Zsqrtd.re heq
      simp [iG] at hre
      have hsq : 2 * (π.im * π.im) = (p : ℤ) := by
        have h := hπ_norm; simp [Zsqrtd.norm] at h; rw [← hre] at h; linarith
      have h2dvd : (2 : ℤ) ∣ (p : ℤ) := ⟨π.im * π.im, hsq.symm⟩
      have : 2 ∣ p := by exact_mod_cast h2dvd
      have := (Nat.dvd_prime hp).mp this
      omega
  have hclassify : ∀ x : GaussianInt, x.norm = (p ^ (m + 1) : ℤ) → ¬ ((p : GaussianInt) ∣ x) →
      (∃ u : GaussianInt, IsUnit u ∧ x = u * π ^ (m + 1)) ∨
      (∃ u : GaussianInt, IsUnit u ∧ x = u * (star π) ^ (m + 1)) := by
    intro x hx hx_ndvd
    have hprod : x * star x = π ^ (m + 1) * (star π) ^ (m + 1) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hx, ← mul_pow, ← hp_split]
      push_cast; rfl
    have hnot_both : ¬ (π ∣ x ∧ star π ∣ x) := by
      rintro ⟨h1, ⟨c, rfl⟩⟩
      have hπc : π ∣ c := (hπ_prime.dvd_or_dvd h1).resolve_left (fun h =>
        hnot_assoc (hπ_prime.associated_of_dvd hπs_prime h))
      obtain ⟨d, rfl⟩ := hπc
      apply hx_ndvd
      refine ⟨d, ?_⟩
      rw [hp_split]; ring
    by_cases h1 : π ∣ x
    · have h2 : ¬ (star π ∣ x) := fun h => hnot_both ⟨h1, h⟩
      have hdvd_s : (star π) ^ (m + 1) ∣ star x :=
        prime_pow_dvd_of_not_dvd_left hπs_prime h2 (m + 1) ⟨π ^ (m + 1), by rw [hprod]; ring⟩
      obtain ⟨c, hc⟩ := hdvd_s
      have hx_eq : x = star c * π ^ (m + 1) := by
        have := congrArg star hc
        simpa [mul_comm] using this
      have hcu : IsUnit (star c) := by
        have hcn : (star c).norm * (p ^ (m + 1) : ℤ) = (p ^ (m + 1) : ℤ) := by
          have := congrArg Zsqrtd.norm hx_eq
          rw [hx, Zsqrtd.norm_mul, gaussian_norm_pow, hπ_norm] at this
          exact this.symm
        have hpos : (0 : ℤ) < (p ^ (m + 1) : ℤ) := by positivity
        have hc1 : (star c).norm = 1 := by nlinarith
        exact Zsqrtd.norm_eq_one_iff.mp (by omega)
      left; exact ⟨star c, hcu, hx_eq⟩
    · have hdvd_s : π ^ (m + 1) ∣ star x :=
        prime_pow_dvd_of_not_dvd_left hπ_prime h1 (m + 1) ⟨(star π) ^ (m + 1), by rw [hprod]⟩
      obtain ⟨c, hc⟩ := hdvd_s
      have hx_eq : x = star c * (star π) ^ (m + 1) := by
        have := congrArg star hc
        simpa [mul_comm] using this
      have hcu : IsUnit (star c) := by
        have hcn : (star c).norm * (p ^ (m + 1) : ℤ) = (p ^ (m + 1) : ℤ) := by
          have := congrArg Zsqrtd.norm hx_eq
          rw [hx, Zsqrtd.norm_mul, gaussian_norm_pow, Zsqrtd.norm_conj π, hπ_norm] at this
          exact this.symm
        have hpos : (0 : ℤ) < (p ^ (m + 1) : ℤ) := by positivity
        have hc1 : (star c).norm = 1 := by nlinarith
        exact Zsqrtd.norm_eq_one_iff.mp (by omega)
      right; exact ⟨star c, hcu, hx_eq⟩
  rcases hclassify α hα hα_ndvd with ⟨ua, hua, rfl⟩ | ⟨ua, hua, rfl⟩ <;>
  rcases hclassify β hβ hβ_ndvd with ⟨ub, hub, rfl⟩ | ⟨ub, hub, rfl⟩
  · obtain ⟨ub', hub'⟩ := hub
    refine ⟨ua * (ub'⁻¹ : GaussianIntˣ), gaussian_unit_cases (hua.mul (ub'⁻¹).isUnit), ?_⟩
    left
    have : (ub'⁻¹ : GaussianIntˣ) * ub = 1 := by rw [← hub']; exact Units.inv_mul ub'
    calc ua * π ^ (m + 1) = ua * ((ub'⁻¹ : GaussianIntˣ) * ub) * π ^ (m + 1) := by rw [this, mul_one]
      _ = ua * (ub'⁻¹ : GaussianIntˣ) * (ub * π ^ (m + 1)) := by ring
  · obtain ⟨ub', hub'⟩ := hub.map (starRingEnd GaussianInt)
    have hsb : star (ub * (star π) ^ (m + 1)) = star ub * π ^ (m + 1) := by simp
    refine ⟨ua * (ub'⁻¹ : GaussianIntˣ), gaussian_unit_cases (hua.mul (ub'⁻¹).isUnit), ?_⟩
    right
    rw [hsb]
    have : (ub'⁻¹ : GaussianIntˣ) * star ub = 1 := by
      have : (ub' : GaussianInt) = star ub := hub'
      rw [← this]; exact Units.inv_mul ub'
    calc ua * π ^ (m + 1) = ua * ((ub'⁻¹ : GaussianIntˣ) * star ub) * π ^ (m + 1) := by
          rw [this, mul_one]
      _ = ua * (ub'⁻¹ : GaussianIntˣ) * (star ub * π ^ (m + 1)) := by ring
  · obtain ⟨ub', hub'⟩ := hub.map (starRingEnd GaussianInt)
    have hsb : star (ub * π ^ (m + 1)) = star ub * (star π) ^ (m + 1) := by simp
    refine ⟨ua * (ub'⁻¹ : GaussianIntˣ), gaussian_unit_cases (hua.mul (ub'⁻¹).isUnit), ?_⟩
    right
    rw [hsb]
    have : (ub'⁻¹ : GaussianIntˣ) * star ub = 1 := by
      have : (ub' : GaussianInt) = star ub := hub'
      rw [← this]; exact Units.inv_mul ub'
    calc ua * (star π) ^ (m + 1) = ua * ((ub'⁻¹ : GaussianIntˣ) * star ub) * (star π) ^ (m + 1) := by
          rw [this, mul_one]
      _ = ua * (ub'⁻¹ : GaussianIntˣ) * (star ub * (star π) ^ (m + 1)) := by ring
  · obtain ⟨ub', hub'⟩ := hub
    refine ⟨ua * (ub'⁻¹ : GaussianIntˣ), gaussian_unit_cases (hua.mul (ub'⁻¹).isUnit), ?_⟩
    left
    have : (ub'⁻¹ : GaussianIntˣ) * ub = 1 := by rw [← hub']; exact Units.inv_mul ub'
    calc ua * (star π) ^ (m + 1) = ua * ((ub'⁻¹ : GaussianIntˣ) * ub) * (star π) ^ (m + 1) := by
          rw [this, mul_one]
      _ = ua * (ub'⁻¹ : GaussianIntˣ) * (ub * (star π) ^ (m + 1)) := by ring

end GaussianUFD

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

open OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1 Classical in
theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1
  intro p hp hp5 m K _ _ hcard t htsq htndvd
  letI := Classical.decEq K
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  haveI : CharP K p := charP_of_card hp_nat hcard
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have ht0 : t ≠ 0 := fun h => htndvd (by rw [h]; exact dvd_zero _)
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_nat.odd_of_ne_two (by omega))
  have hq_odd : p ^ (m + 1) % 2 = 1 := Nat.odd_iff.mp ((hp_nat.odd_of_ne_two (by omega)).pow)
  by_cases h4dvd : 4 ∣ p ^ (m + 1) - 1
  · have h4dvdK : 4 ∣ Fintype.card K - 1 := hcard ▸ h4dvd
    have hcyc : IsCyclic Kˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    set J : GaussianInt := jacobiJ g hg
    have hJnorm : J.norm = (p ^ (m + 1) : ℤ) := by
      have := jacobiJ_norm h2 g hg h4dvdK
      rw [hcard] at this
      exact_mod_cast this
    have hJsq : J.re ^ 2 + J.im ^ 2 = (p ^ (m + 1) : ℤ) := by
      have h := hJnorm
      simp [Zsqrtd.norm] at h
      linarith [sq J.re, sq J.im]
    by_cases hp4 : p % 4 = 3
    · have hndvd_rhs : ¬ ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 4 * (g0 : ℤ) ^ 2 := by
        rintro ⟨g0, _, hdg⟩
        have h2t : (2 : ℤ) ∣ t := by
          have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p ^ (m + 1) : ℤ) - 2 * (g0 : ℤ) ^ 2, by linarith⟩
          exact Int.prime_two.dvd_of_dvd_pow this
        obtain ⟨u, rfl⟩ := h2t
        have hsum : u ^ 2 + (g0 : ℤ) ^ 2 = (p ^ (m + 1) : ℤ) := by linarith
        have hpd : (p : ℤ) ∣ u ^ 2 + (g0 : ℤ) ^ 2 := by
          rw [hsum]; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)
        have hpu := (prime_dvd_re_im_of_mod_four_eq_three hp_nat hp4 hpd).1
        exact htndvd (dvd_mul_of_dvd_right hpu 2)
      rw [if_neg hndvd_rhs]
      have hpdJ : (p : ℤ) ∣ J.re ^ 2 + J.im ^ 2 := by
        rw [hJsq]; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)
      have ⟨hpJr, hpJi⟩ := prime_dvd_re_im_of_mod_four_eq_three hp_nat hp4 hpdJ
      have hemp : (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A _ ⟨hA, htr⟩
        have htr' := wTrace_A0_via_jacobi h2 g hg h4dvdK hA
        rw [hcard] at htr'
        have htr'' : t = -2 * (qChar g hg (-1) * qChar g hg A ^ 3 * J).re := by
          rw [← htr]
          simpa using htr'
        have hp_dvd_t : (p : ℤ) ∣ t := by
          rw [htr'']
          set w := qChar g hg (-1) * qChar g hg A ^ 3
          have hre : (w * J).re = w.re * J.re - w.im * J.im := by
            show w.re * J.re + (-1) * w.im * J.im = w.re * J.re - w.im * J.im
            ring
          rw [hre]
          exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hpJr _)
            (dvd_mul_of_dvd_right hpJi _)) _
        exact htndvd hp_dvd_t
      rw [hemp, Finset.card_empty, mul_zero]
    · have hp1 : p % 4 = 1 := by omega
      have hndvd_tr1 := not_dvd_trace_one_of_mod_four_eq_one (K := K) hp_nat hp5 hp1 hcard
      have hp_ndvd_J : ¬ ((p : GaussianInt) ∣ J) := by
        rintro ⟨c, hc⟩
        apply hndvd_tr1
        dsimp only [J] at hc
        rw [wTrace_A0_via_jacobi h2 g hg h4dvdK one_ne_zero, hc]
        set w := qChar g hg (-1) * qChar g hg 1 ^ 3
        have hre : (w * ((p : GaussianInt) * c)).re = (p : ℤ) * (w * c).re := by
          have : w * ((p : GaussianInt) * c) = (p : GaussianInt) * (w * c) := by ring
          rw [this]
          change (p : ℤ) * (w * c).re + (-1) * 0 * (w * c).im = (p : ℤ) * (w * c).re
          ring
        rw [hre]
        exact ⟨-2 * (w * c).re, by ring⟩
      have hJre_ne : J.re ≠ 0 := by
        intro h0
        have hsq : J.im ^ 2 = (p ^ (m + 1) : ℤ) := by
          rw [h0] at hJsq; simpa using hJsq
        have hpi : (p : ℤ) ∣ J.im :=
          (Nat.prime_iff_prime_int.mp hp_nat).dvd_of_dvd_pow
            (by rw [hsq]; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m))
        obtain ⟨k, hk⟩ := hpi
        apply hp_ndvd_J
        refine ⟨⟨0, k⟩, ?_⟩
        ext <;> simp [h0, hk]
      have hJim_ne : J.im ≠ 0 := by
        intro h0
        have hsq : J.re ^ 2 = (p ^ (m + 1) : ℤ) := by
          rw [h0] at hJsq; simpa using hJsq
        have hpr : (p : ℤ) ∣ J.re :=
          (Nat.prime_iff_prime_int.mp hp_nat).dvd_of_dvd_pow
            (by rw [hsq]; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m))
        obtain ⟨k, hk⟩ := hpr
        apply hp_ndvd_J
        refine ⟨⟨k, 0⟩, ?_⟩
        ext <;> simp [h0, hk]
      have hJre_ne_im : J.re ≠ J.im ∧ J.re ≠ -J.im := by
        have hq_odd' : (p ^ (m + 1) : ℤ) % 2 = 1 := by exact_mod_cast hq_odd
        constructor <;> intro heq
        · have : 2 * J.im ^ 2 = (p ^ (m + 1) : ℤ) := by rw [heq] at hJsq; linarith
          omega
        · have : 2 * J.im ^ 2 = (p ^ (m + 1) : ℤ) := by rw [heq] at hJsq; nlinarith
          omega
      by_cases hex : ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 4 * (g0 : ℤ) ^ 2
      · rw [if_pos hex]
        obtain ⟨g0, _, hdg⟩ := hex
        have h2t : (2 : ℤ) ∣ t := by
          have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p ^ (m + 1) : ℤ) - 2 * (g0 : ℤ) ^ 2, by linarith⟩
          exact Int.prime_two.dvd_of_dvd_pow this
        obtain ⟨u, ht_eq⟩ := h2t
        set α : GaussianInt := ⟨-u, (g0 : ℤ)⟩
        have hα_norm : α.norm = (p ^ (m + 1) : ℤ) := by
          rw [gaussian_norm_eq]; dsimp [α]; rw [ht_eq] at hdg; linarith
        have hα_ndvd : ¬ ((p : GaussianInt) ∣ α) := by
          rintro ⟨c, hc⟩
          have hre := congrArg Zsqrtd.re hc
          change -u = (p : ℤ) * c.re + (-1) * 0 * c.im at hre
          have hpu : (p : ℤ) ∣ u := ⟨-c.re, by linarith⟩
          exact htndvd (by rw [ht_eq]; exact dvd_mul_of_dvd_right hpu 2)
        obtain ⟨w0, hw0_mu, hw0_eq⟩ :=
          gaussian_prime_pow_unique hp_nat hp5 m hα_norm hJnorm hα_ndvd hp_ndvd_J
        have hex_w : ∃ w : GaussianInt, (w = 1 ∨ w = iG ∨ w = -1 ∨ w = -iG) ∧
            -2 * (w * J).re = t := by
          rcases hw0_eq with h1 | h2'
          · refine ⟨w0, hw0_mu, ?_⟩
            have hre := congrArg Zsqrtd.re h1
            simp only [α] at hre
            omega
          · refine ⟨star w0, ?_, ?_⟩
            · rcases hw0_mu with rfl | rfl | rfl | rfl
              · left; ext <;> decide
              · right; right; right; exact star_iG
              · right; right; left; ext <;> decide
              · right; left; ext <;> decide
            · have hre1 := congrArg Zsqrtd.re h2'
              have hre2 : (star w0 * J).re = (w0 * star J).re := by
                have := congrArg Zsqrtd.re (star_mul' (star w0) J)
                simpa [mul_comm] using this.symm
              simp only [α] at hre1
              omega
        obtain ⟨w, hw_mu, hwt⟩ := hex_w
        have huniq : ∀ w' : GaussianInt, (w' = 1 ∨ w' = iG ∨ w' = -1 ∨ w' = -iG) →
            -2 * (w' * J).re = t → w' = w := by
          intro w' hw'_mu hw't
          have hre_eq : (w' * J).re = (w * J).re := by omega
          have hre1 : (1 * J).re = J.re := by simp
          have hrei : (iG * J).re = -J.im := by
            show 0 * J.re + (-1) * 1 * J.im = -J.im; ring
          have hrem1 : ((-1 : GaussianInt) * J).re = -J.re := by simp
          have hremi : ((-iG) * J).re = J.im := by
            show (-0) * J.re + (-1) * (-1) * J.im = J.im; ring
          rcases hw'_mu with rfl | rfl | rfl | rfl <;>
          rcases hw_mu with rfl | rfl | rfl | rfl <;>
          simp only [hre1, hrei, hrem1, hremi] at hre_eq <;>
          first | rfl | exfalso; omega
        set ζ : GaussianInt := star w * qChar g hg (-1)
        have hζ_mu : ζ = 1 ∨ ζ = iG ∨ ζ = -1 ∨ ζ = -iG := by
          have hm1 := qChar_mem_mu4 g hg h4dvdK (neg_ne_zero.mpr one_ne_zero)
          rcases hw_mu with rfl | rfl | rfl | rfl <;>
          rcases hm1 with h1 | h1 | h1 | h1 <;>
          dsimp [ζ] <;> rw [h1] <;>
          first | (left; ext <;> decide) | (right; left; ext <;> decide) |
                  (right; right; left; ext <;> decide) | (right; right; right; ext <;> decide)
        have hfilt_eq :
            (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
              (p ^ (m + 1) : ℤ) -
                (((Finset.univ : Finset (K × K)).filter
                  (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t) =
            (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧ qChar g hg A = ζ) := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hA, htr⟩
            refine ⟨hA, ?_⟩
            have htr' := wTrace_A0_via_jacobi h2 g hg h4dvdK hA
            rw [hcard] at htr'
            have htr'' : -2 * (qChar g hg (-1) * qChar g hg A ^ 3 * J).re = t := by
              rw [← htr]
              simpa using htr'.symm
            have hmuA : qChar g hg (-1) * qChar g hg A ^ 3 = 1 ∨
                qChar g hg (-1) * qChar g hg A ^ 3 = iG ∨
                qChar g hg (-1) * qChar g hg A ^ 3 = -1 ∨
                qChar g hg (-1) * qChar g hg A ^ 3 = -iG := by
              rw [← star_qChar_eq_cube g hg h4dvdK A]
              have h1 := qChar_mem_mu4 g hg h4dvdK (neg_ne_zero.mpr one_ne_zero)
              have h2' := qChar_mem_mu4 g hg h4dvdK hA
              rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2' with h2' | h2' | h2' | h2' <;>
              rw [h1, h2'] <;>
              first | (left; ext <;> decide) | (right; left; ext <;> decide) |
                      (right; right; left; ext <;> decide) | (right; right; right; ext <;> decide)
            have heq := huniq _ hmuA htr''
            rw [← star_qChar_eq_cube g hg h4dvdK A] at heq
            have hmul := congrArg (fun z => star w * z * qChar g hg A) heq
            have hww : star w * w = 1 := by
              rcases hw_mu with rfl | rfl | rfl | rfl <;> ext <;> decide
            have hAA : star (qChar g hg A) * qChar g hg A = 1 := by
              rw [mul_comm]; exact qChar_mul_star_of_ne_zero g hg h4dvdK hA
            dsimp [ζ]
            calc qChar g hg A = 1 * qChar g hg A := (one_mul _).symm
              _ = (star w * w) * qChar g hg A := by rw [hww]
              _ = star w * (qChar g hg (-1) * star (qChar g hg A)) * qChar g hg A := by rw [← heq]
              _ = star w * qChar g hg (-1) * (star (qChar g hg A) * qChar g hg A) := by ring
              _ = star w * qChar g hg (-1) := by rw [hAA, mul_one]
          · rintro ⟨hA, hχA⟩
            refine ⟨hA, ?_⟩
            have htr' := wTrace_A0_via_jacobi h2 g hg h4dvdK hA
            rw [hcard] at htr'
            have hw_eq : qChar g hg (-1) * qChar g hg A ^ 3 = w := by
              rw [← star_qChar_eq_cube g hg h4dvdK A, hχA]
              dsimp [ζ]
              rw [star_mul', star_star]
              have hm1 : qChar g hg (-1) * star (qChar g hg (-1)) = 1 :=
                qChar_mul_star_of_ne_zero g hg h4dvdK (neg_ne_zero.mpr one_ne_zero)
              calc qChar g hg (-1) * (w * star (qChar g hg (-1)))
                  = (qChar g hg (-1) * star (qChar g hg (-1))) * w := by ring
                _ = w := by rw [hm1, one_mul]
            rw [hw_eq, hwt] at htr'
            simpa using htr'
        rw [hfilt_eq]
        have := card_qChar_fiber g hg h4dvdK hζ_mu
        rwa [hcard] at this
      · rw [if_neg hex]
        have hemp : (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
            (p ^ (m + 1) : ℤ) -
              (((Finset.univ : Finset (K × K)).filter
                (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A _ ⟨hA, htr⟩
          have htr' := wTrace_A0_via_jacobi h2 g hg h4dvdK hA
          rw [hcard] at htr'
          set w := qChar g hg (-1) * qChar g hg A ^ 3
          have htr'' : t = -2 * (w * J).re := by
            rw [← htr]; simpa using htr'
          have hw_norm : w.norm = 1 := by
            dsimp [w]
            rw [← star_qChar_eq_cube g hg h4dvdK A, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
            have h1 : (qChar g hg (-1)).norm = 1 := by
              rcases qChar_mem_mu4 g hg h4dvdK (neg_ne_zero.mpr one_ne_zero) with h | h | h | h <;>
              rw [h] <;> decide
            have h2' : (qChar g hg A).norm = 1 := by
              rcases qChar_mem_mu4 g hg h4dvdK hA with h | h | h | h <;> rw [h] <;> decide
            rw [h1, h2', one_mul]
          have hwJ_norm : (w * J).norm = (p ^ (m + 1) : ℤ) := by
            rw [Zsqrtd.norm_mul, hw_norm, one_mul, hJnorm]
          have hwJ_sq : (w * J).re ^ 2 + (w * J).im ^ 2 = (p ^ (m + 1) : ℤ) := by
            rw [← gaussian_norm_eq]; exact hwJ_norm
          have him_ne : (w * J).im ≠ 0 := by
            intro h0
            have hsq : (w * J).re ^ 2 = (p ^ (m + 1) : ℤ) := by
              rw [h0] at hwJ_sq; simpa using hwJ_sq
            have hpr : (p : ℤ) ∣ (w * J).re :=
              (Nat.prime_iff_prime_int.mp hp_nat).dvd_of_dvd_pow
                (by rw [hsq]; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m))
            exact htndvd (by rw [htr'']; exact dvd_mul_of_dvd_right hpr _)
          apply hex
          refine ⟨(w * J).im.natAbs, Int.natAbs_pos.mpr him_ne, ?_⟩
          have hna : (((w * J).im.natAbs : ℤ)) ^ 2 = (w * J).im ^ 2 := by
            rw [sq, sq, Int.natAbs_mul_self']
          rw [hna, htr'']
          linarith
        rw [hemp, Finset.card_empty, mul_zero]
  · -- Case ¬ 4 ∣ q - 1 (so q % 4 = 3)
    have hq3 : p ^ (m + 1) % 4 = 3 := by omega
    have hndvd_rhs : ¬ ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 4 * (g0 : ℤ) ^ 2 := by
      rintro ⟨g0, _, hdg⟩
      have h2t : (2 : ℤ) ∣ t := by
        have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p ^ (m + 1) : ℤ) - 2 * (g0 : ℤ) ^ 2, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      obtain ⟨u, rfl⟩ := h2t
      have hsum : u ^ 2 + (g0 : ℤ) ^ 2 = (p ^ (m + 1) : ℤ) := by linarith
      have hu4 : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
        have := Int.emod_nonneg u (by omega : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < 4)
        have hsq_mod : u ^ 2 % 4 = (u % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq_mod]
        interval_cases (u % 4) <;> omega
      have hg4 : (g0 : ℤ) ^ 2 % 4 = 0 ∨ (g0 : ℤ) ^ 2 % 4 = 1 := by
        have hsq_mod : (g0 : ℤ) ^ 2 % 4 = ((g0 : ℤ) % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq_mod]
        have : (g0 : ℤ) % 4 = 0 ∨ (g0 : ℤ) % 4 = 1 ∨ (g0 : ℤ) % 4 = 2 ∨ (g0 : ℤ) % 4 = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> omega
      have hq3' : (p ^ (m + 1) : ℤ) % 4 = 3 := by exact_mod_cast hq3
      omega
    rw [if_neg hndvd_rhs]
    have hnsq_neg1 : ¬ IsSquare (-1 : K) :=
      not_isSquare_neg_one_of_not_dvd_four h2 (by rw [hcard]; exact h4dvd)
    have heta_neg1 : eta (-1 : K) = -1 := by
      simp [eta, neg_ne_zero.mpr one_ne_zero, hnsq_neg1]
    have hemp : (Finset.univ : Finset K).filter (fun A => A ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _ ⟨_, htr⟩
      have htr0 : (Fintype.card K : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1)).card : ℤ) = 0 := by
        rw [trace_A0_eq_neg_sum_eta h2 A]
        have hneg : (∑ x : K, eta (x ^ 3 + A * x)) = -(∑ x : K, eta (x ^ 3 + A * x)) := by
          have hsh : (∑ x : K, eta (x ^ 3 + A * x)) =
              ∑ x : K, eta ((-x) ^ 3 + A * (-x)) :=
            (Fintype.sum_equiv (Equiv.neg K) _ _ (fun _ => rfl)).symm
          conv_lhs => rw [hsh]
          calc
            (∑ x : K, eta ((-x) ^ 3 + A * (-x)))
                = ∑ x : K, eta ((-1 : K) * (x ^ 3 + A * x)) := by
                  refine Finset.sum_congr rfl fun x _ => by congr 1; ring
            _ = ∑ x : K, eta (-1 : K) * eta (x ^ 3 + A * x) :=
                  Finset.sum_congr rfl fun x _ => eta_mul _ _
            _ = eta (-1 : K) * ∑ x : K, eta (x ^ 3 + A * x) := (Finset.mul_sum _ _ _).symm
            _ = -(∑ x : K, eta (x ^ 3 + A * x)) := by rw [heta_neg1]; ring
        omega
      rw [hcard] at htr0
      have : t = 0 := by
        rw [← htr]
        simpa using htr0
      exact ht0 this
    rw [hemp, Finset.card_empty, mul_zero]
