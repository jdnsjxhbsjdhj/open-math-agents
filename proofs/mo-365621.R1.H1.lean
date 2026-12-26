import OMAReductions.R_mo_365621_R1
import Mathlib

namespace OMA.P_mo_365621_R1_H1

open OMA.S_mo_365621 Filter Asymptotics Finset
open scoped BigOperators Topology

/-!
Proof of `OMA.R_mo_365621_R1.H1`: the truncated singular series at cutoff
`Q(2n) = floor((2n)^(1/16))` is asymptotically equivalent to the Hardy-Littlewood
singular series `singularSeries (2n)`.
-/

private def Q (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def ramanujanC (q N : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ))

private noncomputable def ramanujanR (q N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))

private noncomputable def fTerm (N q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) * ramanujanR q N

private noncomputable def gPrime (N p : ℕ) : ℝ :=
  if p ∣ N then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma ramanujanC_re (q N : ℕ) : (ramanujanC q N).re = ramanujanR q N := by
  unfold ramanujanC ramanujanR
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ)) =
      ((2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma exp_periodic_mod (q N a : ℕ) (hq : 0 < q) :
    Complex.exp (2 * Real.pi * Complex.I * ((a % q : ℕ) : ℂ) * (N : ℂ) / (q : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ)) := by
  have hdiv : a = a % q + q * (a / q) := by
    have := Nat.mod_add_div a q
    omega
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have harg : 2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((a % q : ℕ) : ℂ) * (N : ℂ) / (q : ℂ) +
      ((a / q * N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [hdiv]
    push_cast
    field_simp [hq0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma full_exp_sum (q N : ℕ) (hq : 0 < q) :
    (∑ a ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ))) =
    if q ∣ N then (q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / (q : ℂ)) with hζ_def
  have hpow : ∀ a : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (N : ℂ) / (q : ℂ)) = ζ ^ a := by
    intro a
    rw [hζ_def, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hdiv : q ∣ N
  · rw [if_pos hdiv]
    obtain ⟨k, hk⟩ := hdiv
    have hζ1 : ζ = 1 := by
      rw [hζ_def, hk]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have harg : 2 * Real.pi * Complex.I * ((q * k : ℕ) : ℂ) / (q : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hq0]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    simp [hζ1]
  · rw [if_neg hdiv]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have h1' : (N : ℂ) / (q : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hk]
        ring
      have h2 : (N : ℂ) / (q : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi h1'
      have h3 : (N : ℂ) = (k : ℂ) * (q : ℂ) := by
        field_simp [hq0] at h2
        rw [h2, mul_comm]
      have h4 : (N : ℤ) = k * (q : ℤ) := by
        exact_mod_cast h3
      have h5 : (q : ℤ) ∣ (N : ℤ) := ⟨k, by linarith⟩
      exact hdiv (Int.ofNat_dvd.mp h5)
    have hζq : ζ ^ q = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (N : ℂ) / (q : ℂ)) =
          (N : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hq0]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I N
    have hgeom : (ζ - 1) * ∑ a ∈ Finset.range q, ζ ^ a = 0 := by
      rw [mul_comm, geom_sum_mul, hζq, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma ramanujanC_one (N : ℕ) : ramanujanC 1 N = 1 := by
  unfold ramanujanC
  simp

private lemma ramanujanC_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ramanujanC p N = if p ∣ N then (p : ℂ) - 1 else -1 := by
  unfold ramanujanC
  have hfilt : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨?_, ha⟩
      intro h0
      subst h0
      simp [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨ha0, ha⟩
      refine ⟨ha, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) ha
  rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_range.mpr hp.pos)]
  rw [full_exp_sum p N hp.pos]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero]
  split_ifs <;> ring

private lemma card_coprime_filter (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  rw [Nat.totient]
  congr 1
  ext a
  simp [Nat.coprime_comm]

private lemma coprime_of_mod_eq {a b m : ℕ} (h : a % m = b % m) (hb : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb

private lemma ramanujanC_mul {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (N : ℕ) : ramanujanC (q₁ * q₂) N = ramanujanC q₁ N * ramanujanC q₂ N := by
  unfold ramanujanC
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  set S₁ := (Finset.range q₁).filter (fun a => Nat.Coprime a q₁)
  set S₂ := (Finset.range q₂).filter (fun a => Nat.Coprime a q₂)
  set S := (Finset.range (q₁ * q₂)).filter (fun a => Nat.Coprime a (q₁ * q₂))
  let φ : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂, φ p ∈ S := by
    rintro ⟨a₁, a₂⟩ hp
    simp only [S₁, S₂, S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨_, hc₁⟩, ⟨_, hc₂⟩⟩
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq₁ hq₂), ?_⟩
    rw [Nat.coprime_mul_iff_right]
    constructor
    · have hmod : φ (a₁, a₂) % q₁ = (a₁ * q₂) % q₁ := by
        dsimp [φ]
        rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
      exact coprime_of_mod_eq hmod (hc₁.mul_left hcop.symm)
    · have hmod : φ (a₁, a₂) % q₂ = (a₂ * q₁) % q₂ := by
        dsimp [φ]
        rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
      exact coprime_of_mod_eq hmod (hc₂.mul_left hcop)
  have hinj : Set.InjOn φ ↑(S₁ ×ˢ S₂) := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hEq
    simp only [Finset.mem_coe, S₁, S₂, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range] at ha hb
    have h1 : (a₁ * q₂) % q₁ = (b₁ * q₂) % q₁ := by
      have ha1 : φ (a₁, a₂) % q₁ = (a₁ * q₂) % q₁ := by
        dsimp [φ]; rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
      have hb1 : φ (b₁, b₂) % q₁ = (b₁ * q₂) % q₁ := by
        dsimp [φ]; rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
      rw [← ha1, ← hb1, hEq]
    have h2 : (a₂ * q₁) % q₂ = (b₂ * q₁) % q₂ := by
      have ha2 : φ (a₁, a₂) % q₂ = (a₂ * q₁) % q₂ := by
        dsimp [φ]; rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
      have hb2 : φ (b₁, b₂) % q₂ = (b₂ * q₁) % q₂ := by
        dsimp [φ]; rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
      rw [← ha2, ← hb2, hEq]
    have ha1b1 : a₁ = b₁ := by
      have hc : a₁ ≡ b₁ [MOD q₁] :=
        Nat.ModEq.cancel_right_of_coprime hcop h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1.1, Nat.mod_eq_of_lt hb.1.1] at hc
    have ha2b2 : a₂ = b₂ := by
      have hc : a₂ ≡ b₂ [MOD q₂] :=
        Nat.ModEq.cancel_right_of_coprime hcop.symm h2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2.1, Nat.mod_eq_of_lt hb.2.1] at hc
    exact Prod.ext ha1b1 ha2b2
  have hcard : (S₁ ×ˢ S₂).card = S.card := by
    rw [Finset.card_product, card_coprime_filter, card_coprime_filter, card_coprime_filter,
      Nat.totient_mul hcop]
  have hsurj : Set.SurjOn φ ↑(S₁ ×ˢ S₂) ↑S :=
    Finset.surjOn_of_injOn_of_card_le φ (fun p hp => hmaps p hp) hinj (le_of_eq hcard.symm)
  refine Finset.sum_bij (fun p _ => φ p) (fun p hp => hmaps p hp) (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)
    (fun b hb => by obtain ⟨p, hp, rfl⟩ := hsurj hb; exact ⟨p, hp, rfl⟩) ?_
  rintro ⟨a₁, a₂⟩ _
  dsimp [φ]
  rw [exp_periodic_mod (q₁ * q₂) N (a₁ * q₂ + a₂ * q₁) (Nat.mul_pos hq₁ hq₂)]
  rw [← Complex.exp_add]
  congr 1
  have hq₁0 : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq₁)
  have hq₂0 : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq₂)
  push_cast
  field_simp [hq₁0, hq₂0]

private lemma ramanujanC_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ramanujanC (∏ p ∈ T, p) N = ∏ p ∈ T, (if p ∣ N then (p : ℂ) - 1 else -1) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [ramanujanC_one]
  | insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    have hpos_s : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    rw [Finset.prod_insert hp, ramanujanC_mul hcop hp_prime.pos hpos_s N,
      ramanujanC_prime hp_prime N, ih hs_prime, Finset.prod_insert hp]

private lemma ramanujanR_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ramanujanR (∏ p ∈ T, p) N = ∏ p ∈ T, (if p ∣ N then (p : ℝ) - 1 else -1) := by
  rw [← ramanujanC_re, ramanujanC_prod_primes T hT N]
  have hcast : (∏ p ∈ T, (if p ∣ N then (p : ℂ) - 1 else -1)) =
      ((∏ p ∈ T, (if p ∣ N then (p : ℝ) - 1 else -1) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hcast, Complex.ofReal_re]

private lemma totient_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
      ih hs_prime, Finset.prod_insert hp]

private lemma squarefree_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

private lemma primeFactors_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hpos_s : ∏ q ∈ s, q ≠ 0 := Nat.ne_of_gt (Finset.prod_pos fun q hq => (hs_prime q hq).pos)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hpos_s,
      hp_prime.primeFactors, ih hs_prime, Finset.singleton_union]

private lemma fTerm_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    fTerm N (∏ p ∈ T, p) = ∏ p ∈ T, gPrime N p := by
  unfold fTerm
  have hsq : Squarefree (∏ p ∈ T, p) := squarefree_prod_primes T hT
  have hmu : (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    norm_cast
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [hmu, totient_prod_primes T hT, ramanujanR_prod_primes T hT N]
  have htot_cast : ((∏ p ∈ T, (p - 1) : ℕ) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := (hT p hp).one_le
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [htot_cast, one_div, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT p hp).two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold gPrime
  split_ifs
  · field_simp [hne]
  · field_simp [hne]

private lemma fTerm_eq_zero_of_not_squarefree (N q : ℕ) (hq : ¬ Squarefree q) :
    fTerm N q = 0 := by
  unfold fTerm
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp

private lemma truncated_eq_powerset_sum (N B M : ℕ) (hBM : B ≤ M) :
    (∑ q ∈ Finset.Icc 1 B, fTerm N q) =
    ∑ T ∈ ((Finset.Icc 1 M).filter Nat.Prime).powerset.filter (fun T => ∏ p ∈ T, p ≤ B),
      ∏ p ∈ T, gPrime N p := by
  set S := (Finset.Icc 1 M).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have h1 : (∑ q ∈ Finset.Icc 1 B, fTerm N q) =
      ∑ q ∈ (Finset.Icc 1 B).filter Squarefree, fTerm N q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : Squarefree q
    · simp [hq]
    · simp [hq, fTerm_eq_zero_of_not_squarefree N q hq]
  rw [h1]
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc] at hT ⊢
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => hS_prime p (hT.1 hp)
    exact ⟨⟨Finset.prod_pos fun p hp => (hT_prime p hp).pos, hT.2⟩, squarefree_prod_primes T hT_prime⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
    have h1' : ∀ p ∈ T₁, p.Prime := fun p hp => hS_prime p (hT₁.1 hp)
    have h2' : ∀ p ∈ T₂, p.Prime := fun p hp => hS_prime p (hT₂.1 hp)
    rw [← primeFactors_prod_primes T₁ h1', ← primeFactors_prod_primes T₂ h2', hEq]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hq.2⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ q := Nat.le_of_dvd hq.1.1 (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hp_prime.one_le, le_trans hp_le (le_trans hq.1.2 hBM)⟩, hp_prime⟩
    · rw [Nat.prod_primeFactors_of_squarefree hq.2]
      exact hq.1.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    exact (fTerm_prod_primes T (fun p hp => hS_prime p (hT.1 hp)) N).symm

private lemma euler_prod_eq (N M : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) (hNM : N ≤ M) :
    (∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 + gPrime N p)) =
    2 * (∏ p ∈ ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p),
          (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  set S := (Finset.Icc 1 M).filter Nat.Prime
  have h2_mem : 2 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    have h2le : 2 ≤ N := Nat.le_of_dvd hN h2
    exact ⟨⟨by norm_num, le_trans h2le hNM⟩, Nat.prime_two⟩
  have hS_erase : S.erase 2 = S.filter (fun p => 2 < p) := by
    ext p
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, h1, hp⟩
      exact ⟨⟨h1, hp⟩, lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩
    · rintro ⟨⟨h1, hp⟩, hgt⟩
      exact ⟨by omega, h1, hp⟩
  rw [← Finset.mul_prod_erase S _ h2_mem, hS_erase]
  have hg2 : 1 + gPrime N 2 = 2 := by
    unfold gPrime
    rw [if_pos h2]
    norm_num
  rw [hg2]
  set Sodd := S.filter (fun p => 2 < p)
  set Nodd := N.primeFactors.filter (fun p => 2 < p)
  have hsub : Nodd ⊆ Sodd := by
    intro p hp
    simp only [Nodd, Sodd, S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_le : p ≤ N := Nat.le_of_dvd hN (Nat.dvd_of_mem_primeFactors hp.1)
    exact ⟨⟨⟨hp_prime.one_le, le_trans hp_le hNM⟩, hp_prime⟩, hp.2⟩
  have hsplit : (∏ p ∈ Sodd, (1 + gPrime N p)) =
      (∏ p ∈ Nodd, (1 + gPrime N p)) * (∏ p ∈ Sodd \ Nodd, (1 + gPrime N p)) := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have hsplit2 : (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      (∏ p ∈ Nodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ Sodd \ Nodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [hsplit, hsplit2]
  have hcomp : (∏ p ∈ Sodd \ Nodd, (1 + gPrime N p)) =
      ∏ p ∈ Sodd \ Nodd, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Finset.mem_sdiff, Sodd, Nodd, S, Finset.mem_filter] at hp
    have hndvd : ¬ p ∣ N := by
      intro hd
      apply hp.2
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp.1.1.2, hd, Nat.ne_of_gt hN⟩, hp.1.2⟩
    unfold gPrime
    rw [if_neg hndvd]
    ring
  have hdiv_prod : (∏ p ∈ Nodd, (1 + gPrime N p)) =
      (∏ p ∈ Nodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ Nodd, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Nodd, Finset.mem_filter] at hp
    have hd : p ∣ N := Nat.dvd_of_mem_primeFactors hp.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    unfold gPrime
    rw [if_pos hd]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2' : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h1, h2']
    ring
  rw [hcomp, hdiv_prod]
  ring

private lemma twinPrimeFactor_pos (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
  have hp3 : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.2
  have hsq : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
  have hlt : 1 / ((p.val : ℝ) - 1) ^ 2 < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

private lemma twinPrime_log_summable :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 :=
    twinPrimeFactor_pos
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) ^ 2))) := by
    simpa [one_div] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have ha : 2 < a.val := a.property.2
    have hb : 2 < b.val := b.property.2
    omega
  have hsum_dom : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) :=
    hsum_nat.comp_injective hinj
  have hsum_log : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
        (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) hsum_dom ?_
    intro p
    have hp3 : 3 ≤ p.val := p.property.2
    have hp3r : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp3
    have hcast : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hx0 : 0 ≤ 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
    have hx1 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hsq
    have hlog_le0 : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt (hpos p)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0, hcast]
    have h1 : 1 - 1 / ((p.val : ℝ) - 1) ^ 2 > 0 := hpos p
    have h2 : (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 * (1 / ((p.val : ℝ) - 1) ^ 2) := by
      set x := 1 / ((p.val : ℝ) - 1) ^ 2
      have h1mx : 0 < 1 - x := h1
      have h1mx' : (1 : ℝ) / 2 ≤ 1 - x := by linarith
      rw [inv_eq_one_div]
      have : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [ne_of_gt h1mx]; ring
      rw [this]
      rw [div_le_iff₀ h1mx]
      nlinarith
    have h3 : -Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) =
        Real.log ((1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹) := by
      rw [Real.log_inv]
    rw [h3]
    exact le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr h1)) h2
  exact hsum_log

private lemma twinPrime_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) :=
  Real.multipliable_of_summable_log twinPrimeFactor_pos twinPrime_log_summable

private lemma twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  unfold twinPrimeConstant
  rw [← Real.rexp_tsum_eq_tprod twinPrimeFactor_pos twinPrime_log_summable]
  exact Real.exp_pos _

private lemma tendsto_twinPrime_partial :
    Tendsto (fun M : ℕ =>
      ∏ p ∈ ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 twinPrimeConstant) := by
  have hHP := twinPrime_multipliable.hasProd
  rw [HasProd] at hHP
  let emb : ℕ → Finset {p : ℕ // p.Prime ∧ 2 < p} := fun M =>
    (((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p)).attach.map
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2,
        (Finset.mem_filter.mp x.2).2⟩, by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          simp only [Subtype.mk.injEq] at h
          exact Subtype.ext h⟩
  have htend : Tendsto emb atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p => p.val), fun M hM => ?_⟩
    intro p hp
    simp only [emb, Finset.mem_map, Finset.mem_attach, true_and]
    have hle : p.val ≤ M := le_trans (Finset.le_sup (f := fun x : {p : ℕ // p.Prime ∧ 2 < p} => x.val) hp) hM
    have hmem : p.val ∈ ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨p.property.1.one_le, hle⟩, p.property.1⟩, p.property.2⟩
    exact ⟨⟨p.val, hmem⟩, Subtype.ext rfl⟩
  have heq : ∀ M : ℕ,
      (∏ p ∈ emb M, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) =
      ∏ p ∈ ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro M
    simp only [emb, Finset.prod_map]
    exact Finset.prod_attach
      (((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p))
      (fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2)
  unfold twinPrimeConstant
  exact (hHP.comp htend).congr (fun M => heq M)

private lemma tail_sum_rpow_summable :
    Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2))) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2))) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.mul_left 4

private noncomputable def C_tail : ℝ :=
  Real.exp (∑' n : ℕ, (4 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)))

private lemma prod_nondiv_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    (∏ p ∈ S, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)) ≤ C_tail := by
  have h1 : (∏ p ∈ S, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)) ≤
      ∏ p ∈ S, Real.exp (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)]
  rw [← Real.exp_sum] at h1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have hterm : ∀ p ∈ S,
      Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).2
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
      have h32 : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
      rw [h32, Real.rpow_add hp0, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hnum : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ Real.sqrt (p : ℝ) / (((p : ℝ) / 2) ^ 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsq
    refine le_trans hnum ?_
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hsqrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp0)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsqrt_sq]
  have hsum_le : (∑ p ∈ S, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ S, (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hterm
  exact le_trans hsum_le (Summable.sum_le_tsum S (fun n _ => by positivity) tail_sum_rpow_summable)

private noncomputable def R_div (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))

private lemma R_div_nonneg (N : ℕ) : 0 ≤ R_div N := by
  unfold R_div
  refine Finset.prod_nonneg fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  positivity

private lemma R_div_pow_bound (N : ℕ) (hN : 0 < N) :
    (R_div N) ^ 64 ≤ ((3 : ℝ) ^ 10000) ^ 64 * (N : ℝ) := by
  unfold R_div
  set A := N.primeFactors.filter (fun p => 2 < p)
  set Asmall := A.filter (fun p => p < 10000)
  set Alarge := A.filter (fun p => ¬ p < 10000)
  have hsplit : (∏ p ∈ A, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) =
      (∏ p ∈ Asmall, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ Alarge, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p < 10000)]
  rw [hsplit, mul_pow]
  have hsmall_le : (∏ p ∈ Asmall, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) ≤ (3 : ℝ) ^ 10000 := by
    have hcard : Asmall.card ≤ 10000 := by
      have hsub : Asmall ⊆ Finset.range 10000 := by
        intro p hp
        simp only [Asmall, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact hp.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hterm : ∀ p ∈ Asmall, 1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ (3 : ℝ) := by
      intro p hp
      simp only [Asmall, A, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hsqrt : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (p : ℝ) := Real.sqrt_sq (by linarith)
      have hdiv : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hAsmall_nonneg : ∀ p ∈ Asmall, 0 ≤ 1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := by
      intro p hp
      simp only [Asmall, A, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    calc (∏ p ∈ Asmall, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)))
        ≤ ∏ _p ∈ Asmall, (3 : ℝ) := Finset.prod_le_prod hAsmall_nonneg hterm
      _ = (3 : ℝ) ^ Asmall.card := Finset.prod_const _
      _ ≤ (3 : ℝ) ^ 10000 := pow_le_pow_right₀ (by norm_num) hcard
  have hsmall_pow : (∏ p ∈ Asmall, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) ^ 64 ≤
      ((3 : ℝ) ^ 10000) ^ 64 := by
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun p hp => ?_) hsmall_le 64
    simp only [Asmall, A, Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hlarge_pow : (∏ p ∈ Alarge, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) ^ 64 ≤ (N : ℝ) := by
    rw [← Finset.prod_pow]
    have hterm : ∀ p ∈ Alarge, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ^ 64 ≤ (p : ℝ) := by
      intro p hp
      simp only [Alarge, A, Finset.mem_filter, not_lt] at hp
      have hp10 : (10000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hsqrt100 : (100 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        calc (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hsqrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have hfrac : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ (1 : ℝ) / 50 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [hsqrt_sq, hsqrt100]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h1 : 1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ (51 : ℝ) / 50 := by linarith
      have h2 : (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ^ 64 ≤ ((51 : ℝ) / 50) ^ 64 :=
        pow_le_pow_left₀ (by positivity) h1 64
      have h3 : ((51 : ℝ) / 50) ^ 64 ≤ (10000 : ℝ) := by
        have ha : ((51 : ℝ) / 50) ^ 4 ≤ (11 : ℝ) / 10 := by norm_num
        have hb : ((11 : ℝ) / 10) ^ 4 ≤ (3 : ℝ) / 2 := by norm_num
        have hc : ((3 : ℝ) / 2) ^ 4 ≤ (10000 : ℝ) := by norm_num
        calc ((51 : ℝ) / 50) ^ 64 = ((((51 : ℝ) / 50) ^ 4) ^ 4) ^ 4 := by ring
          _ ≤ (((11 : ℝ) / 10) ^ 4) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha 4) 4
          _ ≤ ((3 : ℝ) / 2) ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
          _ ≤ 10000 := hc
      linarith
    have hprod_le : (∏ p ∈ Alarge, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ^ 64) ≤
        ∏ p ∈ Alarge, (p : ℝ) :=
      Finset.prod_le_prod (fun p hp => by
        simp only [Alarge, A, Finset.mem_filter] at hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity) hterm
    have hprod_N : (∏ p ∈ Alarge, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hN (by
        have hsub : Alarge ⊆ N.primeFactors := by
          intro p hp
          simp only [Alarge, A, Finset.mem_filter] at hp
          exact hp.1.1
        exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
          (Nat.prod_primeFactors_dvd N))
    exact le_trans hprod_le hprod_N
  exact mul_le_mul hsmall_pow hlarge_pow
    (pow_nonneg (Finset.prod_nonneg fun p hp => by
      simp only [Alarge, A, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity) 64)
    (pow_nonneg (pow_nonneg (by norm_num) 10000) 64)

private lemma prod_sqrt_eq (T : Finset ℕ) :
    (∏ p ∈ T, Real.sqrt (p : ℝ)) = Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod]
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Real.sqrt_mul (Nat.cast_nonneg a)]

private lemma trunc_minus_euler_bound (N B M : ℕ) (hN : 0 < N) (hB : 0 < B) (hBM : B ≤ M) :
    |(∑ q ∈ Finset.Icc 1 B, fTerm N q) -
      ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 + gPrime N p)| ≤
    (1 / Real.sqrt (B : ℝ)) * ((1 + Real.sqrt 2) * C_tail * R_div N) := by
  set S := (Finset.Icc 1 M).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [truncated_eq_powerset_sum N B M hBM, Finset.prod_one_add]
  have hsplit : (∑ T ∈ S.powerset, ∏ p ∈ T, gPrime N p) =
      (∑ T ∈ S.powerset.filter (fun T => ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) +
      (∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hsub : (∑ T ∈ S.powerset.filter (fun T => ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) -
      ((∑ T ∈ S.powerset.filter (fun T => ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) +
       ∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) =
      -(∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p) := by ring
  rw [hsub, abs_neg]
  have habs : |∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, gPrime N p| ≤
      ∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, |gPrime N p| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact le_of_eq (Finset.sum_congr rfl fun T _ => Finset.abs_prod _ _)
  have hrankin : (∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, |gPrime N p|) ≤
      (1 / Real.sqrt (B : ℝ)) *
        ∑ T ∈ S.powerset, ∏ p ∈ T, (Real.sqrt (p : ℝ) * |gPrime N p|) := by
    rw [Finset.mul_sum]
    have h1 : (∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B), ∏ p ∈ T, |gPrime N p|) ≤
        ∑ T ∈ S.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ B),
          (1 / Real.sqrt (B : ℝ)) * ∏ p ∈ T, (Real.sqrt (p : ℝ) * |gPrime N p|) := by
      refine Finset.sum_le_sum fun T hT => ?_
      simp only [Finset.mem_filter, not_le] at hT
      have hB_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hB)
      have hprod_sqrt : (∏ p ∈ T, Real.sqrt (p : ℝ)) = Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) :=
        prod_sqrt_eq T
      rw [Finset.prod_mul_distrib, hprod_sqrt, ← mul_assoc]
      have hge1 : 1 ≤ (1 / Real.sqrt (B : ℝ)) * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_le_div hB_pos]
        exact Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hT.2)
      calc (∏ p ∈ T, |gPrime N p|)
          = 1 * ∏ p ∈ T, |gPrime N p| := (one_mul _).symm
        _ ≤ ((1 / Real.sqrt (B : ℝ)) * Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ)) *
              ∏ p ∈ T, |gPrime N p| :=
            mul_le_mul_of_nonneg_right hge1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    refine le_trans h1 ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun T _ _ => by positivity)
  rw [← Finset.prod_one_add] at hrankin
  refine le_trans habs (le_trans hrankin ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Bound ∏ p ∈ S, (1 + √p * |gPrime N p|) ≤ (1 + √2) * C_tail * R_div N
  set S2 := S.filter (fun p => p = 2)
  set Sodd := S.filter (fun p => 2 < p)
  have hS_part : (∏ p ∈ S, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) =
      (∏ p ∈ S2, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) *
      (∏ p ∈ Sodd, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) := by
    have hdisj : Disjoint S2 Sodd := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hunion : S2 ∪ Sodd = S := by
      ext p
      simp only [S2, Sodd, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        have h2le : 2 ≤ p := (hS_prime p hp).two_le
        rcases eq_or_lt_of_le h2le with h | h
        · left; exact ⟨hp, h.symm⟩
        · right; exact ⟨hp, h⟩
    rw [← Finset.prod_union hdisj, hunion]
  rw [hS_part]
  have hS2_le : (∏ p ∈ S2, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) ≤ 1 + Real.sqrt 2 := by
    by_cases h2 : 2 ∈ S
    · have hS2_eq : S2 = {2} := by
        ext p
        simp only [S2, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h2, h⟩⟩
      rw [hS2_eq, Finset.prod_singleton]
      have hg2 : |gPrime N 2| = 1 := by
        unfold gPrime
        split_ifs <;> norm_num
      rw [hg2, mul_one]
      norm_num
    · have hS2_eq : S2 = ∅ := by
        ext p
        simp only [S2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hp2; subst hp2; exact h2 hp
      rw [hS2_eq, Finset.prod_empty]
      linarith [Real.sqrt_nonneg 2]
  set Sodd_div := Sodd.filter (fun p => p ∣ N)
  set Sodd_ndiv := Sodd.filter (fun p => ¬ p ∣ N)
  have hSodd_part : (∏ p ∈ Sodd, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) =
      (∏ p ∈ Sodd_ndiv, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) *
      (∏ p ∈ Sodd_div, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Sodd (fun p => p ∣ N), mul_comm]
  rw [hSodd_part]
  have hndiv_le : (∏ p ∈ Sodd_ndiv, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) ≤ C_tail := by
    have heq : (∏ p ∈ Sodd_ndiv, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) =
        ∏ p ∈ Sodd_ndiv, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [Sodd_ndiv, Sodd, Finset.mem_filter] at hp
      unfold gPrime
      rw [if_neg hp.2, abs_neg, abs_of_nonneg (by positivity), mul_one_div]
    rw [heq]
    refine prod_nondiv_bound Sodd_ndiv fun p hp => ?_
    simp only [Sodd_ndiv, Sodd, Finset.mem_filter] at hp
    exact ⟨hS_prime p hp.1.1, hp.1.2⟩
  have hdiv_le : (∏ p ∈ Sodd_div, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) ≤ R_div N := by
    unfold R_div
    have hsub : Sodd_div ⊆ N.primeFactors.filter (fun p => 2 < p) := by
      intro p hp
      simp only [Sodd_div, Sodd, Finset.mem_filter] at hp ⊢
      exact ⟨Nat.mem_primeFactors.mpr ⟨hS_prime p hp.1.1, hp.2, Nat.ne_of_gt hN⟩, hp.1.2⟩
    have heq : (∏ p ∈ Sodd_div, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) =
        ∏ p ∈ Sodd_div, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [Sodd_div, Sodd, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      unfold gPrime
      rw [if_pos hp.2, abs_of_nonneg (by positivity), mul_one_div]
    rw [heq, ← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => ?_) (Finset.one_le_prod fun p hp => ?_)
    · simp only [Sodd_div, Sodd, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · simp only [Finset.mem_sdiff, Finset.mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h0 : 0 ≤ Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := by positivity
      linarith
  have hmul1 : (∏ p ∈ Sodd_ndiv, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) *
      (∏ p ∈ Sodd_div, (1 + Real.sqrt (p : ℝ) * |gPrime N p|)) ≤ C_tail * R_div N :=
    mul_le_mul hndiv_le hdiv_le (Finset.prod_nonneg fun _ _ => by positivity)
      (by unfold C_tail; positivity)
  rw [mul_assoc]
  exact mul_le_mul hS2_le hmul1
    (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity))
    (by positivity)

private lemma trunc_minus_singular_bound (N B : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) (hB : 0 < B) :
    |(∑ q ∈ Finset.Icc 1 B, fTerm N q) - singularSeries N| ≤
    (1 / Real.sqrt (B : ℝ)) * ((1 + Real.sqrt 2) * C_tail * R_div N) := by
  have htend_euler : Tendsto
      (fun M : ℕ => ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 + gPrime N p))
      atTop (𝓝 (singularSeries N)) := by
    have h1 : Tendsto
        (fun M : ℕ => 2 * (∏ p ∈ ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => 2 < p),
            (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)))
        atTop (𝓝 (singularSeries N)) := by
      unfold singularSeries
      exact (tendsto_twinPrime_partial.const_mul 2).mul_const _
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (euler_prod_eq N M hN h2 hM).symm
  have htend_abs : Tendsto
      (fun M : ℕ => |(∑ q ∈ Finset.Icc 1 B, fTerm N q) -
        ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 + gPrime N p)|)
      atTop (𝓝 |(∑ q ∈ Finset.Icc 1 B, fTerm N q) - singularSeries N|) :=
    (tendsto_const_nhds.sub htend_euler).abs
  refine le_of_tendsto htend_abs ?_
  filter_upwards [eventually_ge_atTop B] with M hM
  exact trunc_minus_euler_bound N B M hN hB hM

private lemma Q_pow16_gt (N : ℕ) : N < (Q N + 1) ^ 16 := by
  unfold Q
  set s1 := Nat.sqrt N
  set s2 := Nat.sqrt s1
  set s3 := Nat.sqrt s2
  set s4 := Nat.sqrt s3
  have h1 : N < (s1 + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt N
  have h2 : s1 < (s2 + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt s1
  have h3 : s2 < (s3 + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt s2
  have h4 : s3 < (s4 + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt s3
  have h1' : s1 + 1 ≤ (s2 + 1) ^ 2 := h2
  have h2' : s2 + 1 ≤ (s3 + 1) ^ 2 := h3
  have h3' : s3 + 1 ≤ (s4 + 1) ^ 2 := h4
  calc N < (s1 + 1) ^ 2 := h1
    _ ≤ ((s2 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1' 2
    _ = (s2 + 1) ^ 4 := by ring
    _ ≤ ((s3 + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h2' 4
    _ = (s3 + 1) ^ 8 := by ring
    _ ≤ ((s4 + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left h3' 8
    _ = (s4 + 1) ^ 16 := by ring

private lemma tendsto_Q_atTop : Tendsto (fun n : ℕ => Q (2 * n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M ^ 16, fun n hn => ?_⟩
  have h1 : M ^ 16 ≤ 2 * n := by omega
  have hlt : 2 * n < (Q (2 * n) + 1) ^ 16 := Q_pow16_gt (2 * n)
  have h2 : M ^ 16 < (Q (2 * n) + 1) ^ 16 := lt_of_le_of_lt h1 hlt
  have h3 : M < Q (2 * n) + 1 := by
    by_contra h
    push Not at h
    exact not_lt.mpr (Nat.pow_le_pow_left h 16) h2
  omega

private lemma tendsto_R_div_div_sqrt_Q :
    Tendsto (fun n : ℕ => R_div (2 * n) / Real.sqrt (Q (2 * n) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ((3 : ℝ) ^ 10000) ^ 64 * (2 : ℝ) ^ 16
  have hC : 0 < C := by positivity
  have hQ_tend := tendsto_Q_atTop
  have hQ_large : ∀ᶠ n : ℕ in atTop,
      1 ≤ Q (2 * n) ∧ C / ε ^ 64 < ((Q (2 * n) : ℝ)) ^ 16 := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Q (2 * n) := hQ_tend.eventually (eventually_ge_atTop 1)
    have h2 : ∀ᶠ n : ℕ in atTop, C / ε ^ 64 < (Q (2 * n) : ℝ) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (C / ε ^ 64)
      filter_upwards [hQ_tend.eventually (eventually_ge_atTop M)] with n hn
      exact lt_of_lt_of_le hM (by exact_mod_cast hn)
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1, lt_of_lt_of_le hn2 ?_⟩
    have hge1 : (1 : ℝ) ≤ (Q (2 * n) : ℝ) := by exact_mod_cast hn1
    calc (Q (2 * n) : ℝ) = (Q (2 * n) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q (2 * n) : ℝ) ^ 16 := pow_le_pow_right₀ hge1 (by norm_num)
  rw [Filter.eventually_atTop] at hQ_large
  obtain ⟨N₀, hN₀⟩ := hQ_large
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have ⟨hQ1, hQbig⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (R_div_nonneg _) (Real.sqrt_nonneg _))]
  have hN_pos : 0 < 2 * n := by omega
  have hQ_pos : (0 : ℝ) < (Q (2 * n) : ℝ) := by exact_mod_cast hQ1
  have hpow : (R_div (2 * n) / Real.sqrt (Q (2 * n) : ℝ)) ^ 64 < ε ^ 64 := by
    rw [div_pow]
    have hsqrt64 : (Real.sqrt (Q (2 * n) : ℝ)) ^ 64 = ((Q (2 * n) : ℝ)) ^ 32 := by
      have : (64 : ℕ) = 2 * 32 := by norm_num
      rw [this, pow_mul, Real.sq_sqrt (le_of_lt hQ_pos)]
    rw [hsqrt64]
    have hR := R_div_pow_bound (2 * n) hN_pos
    have h2n_lt : ((2 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ 16 * ((Q (2 * n) : ℝ)) ^ 16 := by
      have hlt : 2 * n < (Q (2 * n) + 1) ^ 16 := Q_pow16_gt (2 * n)
      have hle : Q (2 * n) + 1 ≤ 2 * Q (2 * n) := by omega
      have hlt2 : 2 * n ≤ (2 * Q (2 * n)) ^ 16 :=
        le_trans (le_of_lt hlt) (Nat.pow_le_pow_left hle 16)
      calc ((2 * n : ℕ) : ℝ)
          ≤ (((2 * Q (2 * n)) ^ 16 : ℕ) : ℝ) := by exact_mod_cast hlt2
        _ = ((2 * Q (2 * n) : ℕ) : ℝ) ^ 16 := by rw [Nat.cast_pow]
        _ = ((2 : ℝ) * (Q (2 * n) : ℝ)) ^ 16 := by rw [Nat.cast_mul, Nat.cast_ofNat]
        _ = (2 : ℝ) ^ 16 * ((Q (2 * n) : ℝ)) ^ 16 := by rw [mul_pow]
    have hnum : (R_div (2 * n)) ^ 64 ≤ C * ((Q (2 * n) : ℝ)) ^ 16 := by
      calc (R_div (2 * n)) ^ 64 ≤ ((3 : ℝ) ^ 10000) ^ 64 * ((2 * n : ℕ) : ℝ) := hR
        _ ≤ ((3 : ℝ) ^ 10000) ^ 64 * ((2 : ℝ) ^ 16 * ((Q (2 * n) : ℝ)) ^ 16) :=
            mul_le_mul_of_nonneg_left h2n_lt (by positivity)
        _ = C * ((Q (2 * n) : ℝ)) ^ 16 := by ring
    calc (R_div (2 * n)) ^ 64 / ((Q (2 * n) : ℝ)) ^ 32
        ≤ (C * ((Q (2 * n) : ℝ)) ^ 16) / ((Q (2 * n) : ℝ)) ^ 32 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C / ((Q (2 * n) : ℝ)) ^ 16 := by
          have hqne : (Q (2 * n) : ℝ) ≠ 0 := ne_of_gt hQ_pos
          field_simp [hqne]
      _ < ε ^ 64 := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : C < ε ^ 64 * ((Q (2 * n) : ℝ)) ^ 16 := by
            rwa [div_lt_iff₀ (by positivity), mul_comm] at hQbig
          linarith
  by_contra hnot
  push Not at hnot
  exact not_lt.mpr (pow_le_pow_left₀ (le_of_lt hε) hnot 64) hpow

private lemma singularSeries_ge (N : ℕ) : 2 * twinPrimeConstant ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    rw [one_le_div (by linarith)]
    linarith
  nlinarith

end OMA.P_mo_365621_R1_H1

open OMA.P_mo_365621_R1_H1 OMA.S_mo_365621 Filter Asymptotics Finset in
open scoped BigOperators Topology in
theorem OMA.solution : OMA.R_mo_365621_R1.H1 := by
  unfold OMA.R_mo_365621_R1.H1
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiff : Tendsto
        (fun n : ℕ =>
          ((∑ q ∈ Finset.Icc 1 (Q (2 * n)), fTerm (2 * n) q) - singularSeries (2 * n)) /
            singularSeries (2 * n))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
        ((1 + Real.sqrt 2) * C_tail / (2 * twinPrimeConstant)) *
          (R_div (2 * n) / Real.sqrt (Q (2 * n) : ℝ))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, tendsto_Q_atTop.eventually (eventually_ge_atTop 1)]
          with n hn hQ
        rw [Real.norm_eq_abs, abs_div]
        have hSge : 2 * twinPrimeConstant ≤ singularSeries (2 * n) := singularSeries_ge (2 * n)
        have hSpos : 0 < singularSeries (2 * n) :=
          lt_of_lt_of_le (by linarith [twinPrimeConstant_pos]) hSge
        rw [abs_of_pos hSpos]
        have hnum := trunc_minus_singular_bound (2 * n) (Q (2 * n)) (by omega) ⟨n, rfl⟩ hQ
        calc |(∑ q ∈ Finset.Icc 1 (Q (2 * n)), fTerm (2 * n) q) - singularSeries (2 * n)| /
              singularSeries (2 * n)
            ≤ ((1 / Real.sqrt (Q (2 * n) : ℝ)) * ((1 + Real.sqrt 2) * C_tail * R_div (2 * n))) /
              (2 * twinPrimeConstant) := by
              refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hSpos)) ?_
              exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (by unfold C_tail; positivity)) (R_div_nonneg _)))
                (by linarith [twinPrimeConstant_pos]) hSge
          _ = ((1 + Real.sqrt 2) * C_tail / (2 * twinPrimeConstant)) *
                (R_div (2 * n) / Real.sqrt (Q (2 * n) : ℝ)) := by ring
      · simpa using tendsto_R_div_div_sqrt_Q.const_mul
          ((1 + Real.sqrt 2) * C_tail / (2 * twinPrimeConstant))
    have hadd : Tendsto
        (fun n : ℕ =>
          ((∑ q ∈ Finset.Icc 1 (Q (2 * n)), fTerm (2 * n) q) - singularSeries (2 * n)) /
            singularSeries (2 * n) + 1)
        atTop (𝓝 (0 + 1)) := hdiff.add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hSpos : 0 < singularSeries (2 * n) :=
      lt_of_lt_of_le (by linarith [twinPrimeConstant_pos]) (singularSeries_ge (2 * n))
    have hSne : singularSeries (2 * n) ≠ 0 := ne_of_gt hSpos
    dsimp only [Pi.div_apply]
    change ((∑ q ∈ Finset.Icc 1 (Q (2 * n)), fTerm (2 * n) q) - singularSeries (2 * n)) /
        singularSeries (2 * n) + 1 =
      (∑ q ∈ Finset.Icc 1 (Q (2 * n)), fTerm (2 * n) q) / singularSeries (2 * n)
    rw [sub_div, div_self hSne, sub_add_cancel]
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hSpos : 0 < singularSeries (2 * n) :=
      lt_of_lt_of_le (by linarith [twinPrimeConstant_pos]) (singularSeries_ge (2 * n))
    exact ne_of_gt hSpos

