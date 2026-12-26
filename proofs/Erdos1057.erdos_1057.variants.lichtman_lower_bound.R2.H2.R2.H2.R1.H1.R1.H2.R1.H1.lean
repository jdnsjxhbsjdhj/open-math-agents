import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1`:
Elementary Selberg upper bound sieve showing that the number of `z`-rough integers in `(A, B]`
is at most `(B - A) / log z + z ^ 2` for `A <= B` and `2 <= z`.
-/

-- Step Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy

open Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1

private lemma harmonic_ge_log_succ (z : ℕ) (hz : 1 ≤ z) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog := Real.log_lt_log (by norm_num) hlt
    rw [Real.log_exp] at hlog
    norm_num at hlog ⊢
    linarith
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hratio_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (by positivity) (by positivity)] at hstep
    have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; field_simp; ring
    rw [hsub] at hstep
    linarith

private lemma harmonic_ge_log (z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  have hle : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast Nat.le_succ z)
  exact le_trans hle (harmonic_ge_log_succ z hz)

private lemma rad_squarefree (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  have hgen : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hq_pr := hs q hq
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (hp.coprime_iff_not_dvd).mpr (fun hd => hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
      exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩
  exact hgen n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma rad_dvd (n : ℕ) : (∏ p ∈ n.primeFactors, p) ∣ n := by
  refine Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact Nat.dvd_of_mem_primeFactors hp

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_pr := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hd => hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
    rw [hcop.primeFactors_mul, hp.primeFactors, ih hs, Finset.singleton_union]

private lemma prod_primeFactors_eq_of_squarefree {g : ℕ} (hg : Squarefree g) :
    ∏ p ∈ g.primeFactors, p = g := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have h1 := Nat.prod_primeFactors_pow_factorization hg0
  have hfac : ∀ p ∈ g.primeFactors, g.factorization p = 1 := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ g.factorization p := by
      have hpos : g.factorization p ≠ 0 :=
        (Finsupp.mem_support_iff).mp (by rwa [Nat.support_factorization])
      omega
    have hle1 : g.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ g.factorization p := by omega
      have hpp : p ^ 2 ∣ g := dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd g p)
      rw [sq] at hpp
      exact hp_pr.not_isUnit (hg p hpp)
    omega
  calc ∏ p ∈ g.primeFactors, p
      = ∏ p ∈ g.primeFactors, p ^ (g.factorization p) := by
        refine Finset.prod_congr rfl (fun p hp => by rw [hfac p hp, pow_one])
    _ = g := h1.symm

private lemma sum_rad_eq_le_inv_totient (z g : ℕ) (hg : Squarefree g) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => (∏ p ∈ n.primeFactors, p) = g), (1 : ℝ) / (n : ℝ) ≤
      (1 : ℝ) / (Nat.totient g : ℝ) := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
  have hphi_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg1
  have hprod_tot : ((Nat.totient g : ℝ) * ∏ p ∈ g.primeFactors, (p : ℝ)) =
      (g : ℝ) * ∏ p ∈ g.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient g * ∏ p ∈ g.primeFactors, p : ℕ) : ℝ) =
        ((g * ∏ p ∈ g.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors g
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hpm1_pos : ∀ p ∈ g.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hinv_phi : (1 : ℝ) / (Nat.totient g : ℝ) =
      (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors, (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
    have hfactor : ∀ p ∈ g.primeFactors,
        (1 : ℝ) / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have : p - 1 + 1 = p := by omega
        have : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast this
        linarith
      have hpne : (p : ℝ) ≠ 0 := by positivity
      have hpm1ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
      rw [hp_cast] at hpm1ne ⊢
      field_simp
    rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib]
    have hprod_pm1_ne : (∏ p ∈ g.primeFactors, ((p - 1 : ℕ) : ℝ)) ≠ 0 :=
      (Finset.prod_pos hpm1_pos).ne'
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_eq_div, div_div, mul_comm (∏ p ∈ g.primeFactors, ((p - 1 : ℕ) : ℝ)) (g : ℝ),
        div_eq_div_iff hphi_pos.ne' (mul_ne_zero hg_ne hprod_pm1_ne)]
    linarith
  -- Geometric series lower bound for each prime p in g.primeFactors
  have hgeom : ∀ p ∈ g.primeFactors,
      ∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h1r_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    rw [le_div_iff₀ h1r_pos]
    have hsum := geom_sum_mul ((1 : ℝ) / (p : ℝ)) (z + 1)
    have hneg : (∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k) * (1 - (1 : ℝ) / (p : ℝ)) =
        1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by linarith
    rw [hneg]
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
    linarith
  have hprod_le : (1 / (g : ℝ)) *
      ∏ p ∈ g.primeFactors, (∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ≤
      (1 : ℝ) / (Nat.totient g : ℝ) := by
    rw [hinv_phi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity)) hgeom
  -- Expand product of sums into sum over functions e : g.primeFactors -> range (z + 1)
  rw [Finset.prod_sum] at hprod_le
  rw [Finset.mul_sum] at hprod_le
  -- Map each n with rad n = g injectively into g.primeFactors.pi (fun _ => range (z + 1))
  let F := (Finset.Icc 1 z).filter (fun n => (∏ p ∈ n.primeFactors, p) = g)
  let T := g.primeFactors.pi (fun _ => Finset.range (z + 1))
  let φ : ℕ → (∀ p ∈ g.primeFactors, ℕ) := fun n p _ => n.factorization p - 1
  have hpf_eq : ∀ n ∈ F, n.primeFactors = g.primeFactors := by
    intro n hn
    have hrad := (Finset.mem_filter.mp hn).2
    rw [← hrad, primeFactors_prod_primes n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hmaps : ∀ n ∈ F, φ n ∈ T := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have hn_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hp_n : p ∈ n.primeFactors := (hpf_eq n hn).symm ▸ hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp_n).two_le
    have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have h2pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have hle2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp2 _
    dsimp [φ]
    omega
  have hinj : ∀ n₁ ∈ F, ∀ n₂ ∈ F, φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Nat.prod_primeFactors_pow_factorization (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega : n₁ ≠ 0)
    have h2 := Nat.prod_primeFactors_pow_factorization (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega : n₂ ≠ 0)
    rw [h1, h2, hpf_eq n₁ hn₁, hpf_eq n₂ hn₂]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hfn1 : 1 ≤ n₁.factorization p := by
      have hp1 : p ∈ n₁.primeFactors := (hpf_eq n₁ hn₁).symm ▸ hp
      have hne : n₁.factorization p ≠ 0 := (Finsupp.mem_support_iff).mp (by rwa [Nat.support_factorization])
      omega
    have hfn2 : 1 ≤ n₂.factorization p := by
      have hp2 : p ∈ n₂.primeFactors := (hpf_eq n₂ hn₂).symm ▸ hp
      have hne : n₂.factorization p ≠ 0 := (Finsupp.mem_support_iff).mp (by rwa [Nat.support_factorization])
      omega
    have hfeq : φ n₁ p hp = φ n₂ p hp := by rw [heq]
    dsimp [φ] at hfeq
    have : n₁.factorization p = n₂.factorization p := by omega
    rw [this]
  have hval : ∀ n ∈ F,
      (1 : ℝ) / (n : ℝ) =
        (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hrad := (Finset.mem_filter.mp hn).2
    have hprod_n : (n : ℝ) = (g : ℝ) * ∏ p ∈ g.primeFactors.attach, ((p.1 : ℝ) ^ (φ n p.1 p.2)) := by
      have hnat : n = (∏ p ∈ n.primeFactors, p) * ∏ p ∈ g.primeFactors.attach, (p.1 ^ (φ n p.1 p.2)) := by
        rw [hpf_eq n hn]
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0, hpf_eq n hn]
        rw [← Finset.prod_attach g.primeFactors (fun p => p ^ n.factorization p),
            ← Finset.prod_attach g.primeFactors (fun p => p), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        have hp_n : p.1 ∈ n.primeFactors := (hpf_eq n hn).symm ▸ p.2
        have hpos : 1 ≤ n.factorization p.1 := by
          have hne : n.factorization p.1 ≠ 0 := (Finsupp.mem_support_iff).mp (by rwa [Nat.support_factorization])
          omega
        dsimp [φ]
        rw [← pow_succ']
        congr 1
        omega
      rw [hrad] at hnat
      conv_lhs => rw [hnat]
      push_cast
      rfl
    rw [hprod_n, one_div_mul_eq_div, one_div, mul_inv, mul_comm ((g : ℝ)⁻¹), ← div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [one_div, inv_pow]
  have hsum_le : ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ≤
      ∑ f ∈ T, (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
    calc ∑ n ∈ F, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ F, (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) :=
          Finset.sum_congr rfl hval
      _ = ∑ f ∈ F.image φ, (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) :=
          (Finset.sum_image (f := fun f => (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2)) hinj).symm
      _ ≤ ∑ f ∈ T, (1 / (g : ℝ)) * ∏ p ∈ g.primeFactors.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro f hf
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
          exact hmaps n hn
  exact le_trans hsum_le hprod_le

private lemma sum_inv_totient_sf_ge_harmonic (z : ℕ) :
    ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      ∑ g ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) := by
  let SF := (Finset.Icc 1 z).filter Squarefree
  have hmaps : ∀ n ∈ Finset.Icc 1 z, (∏ p ∈ n.primeFactors, p) ∈ SF := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    have hrad_pos : 1 ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hrad_le : ∏ p ∈ n.primeFactors, p ≤ z :=
      le_trans (Nat.le_of_dvd (by omega) (rad_dvd n)) hnI.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, rad_squarefree n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum (fun g hg => ?_)
  exact sum_rad_eq_le_inv_totient z g (Finset.mem_filter.mp hg).2

private lemma sum_inv_totient_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  -- Bijection between d.primeFactors.powerset and d.divisors via T ↦ ∏ p ∈ T, p
  have hbij : d.divisors = d.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
    ext a
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨had, _⟩
      refine ⟨a.primeFactors, ?_, ?_⟩
      · intro p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) had, hd0⟩
      · exact prod_primeFactors_eq_of_squarefree (hd.squarefree_of_dvd had)
    · rintro ⟨T, hTd, rfl⟩
      refine ⟨?_, hd0⟩
      refine Finset.prod_primes_dvd d (fun p hp => (Nat.prime_of_mem_primeFactors (hTd hp)).prime) ?_
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (hTd hp)
  have hinj : ∀ T₁ ∈ d.primeFactors.powerset, ∀ T₂ ∈ d.primeFactors.powerset,
      (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := primeFactors_prod_primes T₁ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_primes T₂ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  rw [hbij, Finset.sum_image hinj]
  have htot_prod : ∀ T ∈ d.primeFactors.powerset,
      (1 : ℝ) / (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro T hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    have hnat : Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
      have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps, Finset.prod_insert hps]
          have hp : p.Prime := hS p (Finset.mem_insert_self p s)
          have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
            refine Nat.Coprime.prod_right (fun q hq => ?_)
            have hq_pr := hs q hq
            have hne : p ≠ q := fun heq => hps (heq ▸ hq)
            exact (hp.coprime_iff_not_dvd).mpr (fun hd => hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
          rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]
      exact hgen T hpr
    rw [hnat, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p _ => (one_div _).symm)
  rw [Finset.sum_congr rfl htot_prod, ← Finset.prod_one_add]
  have hprod_tot : ((Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ)) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient d * ∏ p ∈ d.primeFactors, p : ℕ) : ℝ) =
        ((d * ∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors d
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hpm1_pos : ∀ p ∈ d.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hstep : ∀ p ∈ d.primeFactors,
      1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      have : p = (p - 1) + 1 := by omega
      exact_mod_cast this
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
    rw [hp_cast]; field_simp
  rw [Finset.prod_congr rfl hstep, Finset.prod_div_distrib]
  rw [div_eq_div_iff (Finset.prod_pos hpm1_pos).ne' hphi_pos.ne']
  linarith

private lemma mobius_sum_divisors_of_squarefree {k : ℕ} (hk : Squarefree k) :
    ∑ e ∈ k.divisors, (-1 : ℝ) ^ e.primeFactors.card = if k = 1 then 1 else 0 := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hbij : k.divisors = k.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
    ext a
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hak, _⟩
      refine ⟨a.primeFactors, ?_, prod_primeFactors_eq_of_squarefree (hk.squarefree_of_dvd hak)⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) hak, hk0⟩
    · rintro ⟨T, hTk, rfl⟩
      refine ⟨Finset.prod_primes_dvd k (fun p hp => (Nat.prime_of_mem_primeFactors (hTk hp)).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hTk hp)), hk0⟩
  have hinj : ∀ T₁ ∈ k.primeFactors.powerset, ∀ T₂ ∈ k.primeFactors.powerset,
      (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := primeFactors_prod_primes T₁ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_primes T₂ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  rw [hbij, Finset.sum_image hinj]
  have hpf_card : ∀ T ∈ k.primeFactors.powerset,
      (-1 : ℝ) ^ (∏ p ∈ T, p).primeFactors.card = ∏ _p ∈ T, (-1 : ℝ) := by
    intro T hT
    rw [primeFactors_prod_primes T (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)),
      Finset.prod_const]
  rw [Finset.sum_congr rfl hpf_card, ← Finset.prod_one_add]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · rw [if_neg hk1]
    have hne : k.primeFactors.Nonempty := by
      refine ⟨k.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hk1, Nat.minFac_dvd k, hk0⟩⟩
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by norm_num)

private lemma card_Ioc_multiples_error (A B L : ℕ) (hAB : A ≤ B) (hL : 1 ≤ L) :
    |(((Finset.Ioc A B).filter (fun n => L ∣ n)).card : ℝ) - ((B - A : ℕ) : ℝ) / (L : ℝ)| ≤ 1 := by
  have hcard : ((Finset.Ioc A B).filter (fun n => L ∣ n)).card = B / L - A / L := by
    have heq : (Finset.Ioc A B).filter (fun n => L ∣ n) =
        (Finset.Ioc (A / L) (B / L)).image (fun k => L * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hAn, hnB⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr (by linarith)
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right L k⟩
        · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mp hk1 |>.trans_eq (mul_comm k L)
        · exact ((Nat.le_div_iff_mul_le (by omega : 0 < L)).mp hk2).trans_eq' (mul_comm k L)
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (by omega) hab),
      Nat.card_Ioc]
  rw [hcard]
  have hdiv_le : A / L ≤ B / L := Nat.div_le_div_right hAB
  rw [Nat.cast_sub hdiv_le, Nat.cast_sub hAB]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hB1 : ((B / L : ℕ) : ℝ) ≤ (B : ℝ) / (L : ℝ) := Nat.cast_div_le
  have hB2 : (B : ℝ) / (L : ℝ) - 1 < ((B / L : ℕ) : ℝ) := by
    have hlt : B < (B / L + 1) * L := by
      have := Nat.div_add_mod B L
      have := Nat.mod_lt B (by omega : 0 < L)
      nlinarith
    have hlt_r : (B : ℝ) < (((B / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hLpos).mpr hlt_r
    linarith
  have hA1 : ((A / L : ℕ) : ℝ) ≤ (A : ℝ) / (L : ℝ) := Nat.cast_div_le
  have hA2 : (A : ℝ) / (L : ℝ) - 1 < ((A / L : ℕ) : ℝ) := by
    have hlt : A < (A / L + 1) * L := by
      have := Nat.div_add_mod A L
      have := Nat.mod_lt A (by omega : 0 < L)
      nlinarith
    have hlt_r : (A : ℝ) < (((A / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hLpos).mpr hlt_r
    linarith
  rw [sub_div, abs_le]
  constructor <;> linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1

open Real Finset
open scoped BigOperators Classical
open OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro A B z hAB hz
  let SF := (Finset.Icc 1 z).filter Squarefree
  let S : ℝ := ∑ g ∈ SF, (1 : ℝ) / (Nat.totient g : ℝ)
  have h1_in_SF : 1 ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, squarefree_one⟩
  have hS_ge_log : Real.log (z : ℝ) ≤ S :=
    le_trans (harmonic_ge_log z (by omega)) (sum_inv_totient_sf_ge_harmonic z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hS_pos : 0 < S := lt_of_lt_of_le hlogz_pos hS_ge_log
  -- Define optimal Selberg weights lam d for d ∈ Icc 1 z
  let lam : ℕ → ℝ := fun d =>
    if Squarefree d then
      ((-1 : ℝ) ^ d.primeFactors.card / S) * ((d : ℝ) / (Nat.totient d : ℝ)) *
        (∑ m ∈ SF.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ))
    else 0
  have hlam1 : lam 1 = 1 := by
    have hfilt : SF.filter (fun m => m ≤ z / 1 ∧ Nat.Coprime m 1) = SF := by
      ext m
      simp only [SF, Finset.mem_filter, Finset.mem_Icc, Nat.div_one, Nat.coprime_one_right_eq_true, and_true]
      tauto
    dsimp only [lam]
    rw [if_pos squarefree_one, hfilt]
    simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one, Nat.totient_one, div_one, mul_one]
    exact one_div_mul_cancel hS_pos.ne'
  have hlam_abs : ∀ d ∈ Finset.Icc 1 z, |lam d| ≤ 1 := by
    intro d hd
    dsimp only [lam]
    split_ifs with hsq
    · have hsum_nn : 0 ≤ ∑ m ∈ SF.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hdm : 0 ≤ (d : ℝ) / (Nat.totient d : ℝ) := by positivity
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hS_pos,
          abs_of_nonneg hdm, abs_of_nonneg hsum_nn, ← sum_inv_totient_divisors_of_squarefree hsq]
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_one hS_pos]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let P := d.divisors ×ˢ SF.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d)
      have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ SF := by
        intro x hx
        obtain ⟨ha, hm⟩ := Finset.mem_product.mp hx
        have had := (Nat.mem_divisors.mp ha).1
        have ha1 : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hsq.ne_zero)
        have ha_le : x.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) had
        have hm' := Finset.mem_filter.mp hm
        have hmSF := Finset.mem_filter.mp hm'.1
        have hm1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hmSF.1).1
        have hcop_am : Nat.Coprime x.1 x.2 := (hm'.2.2.coprime_dvd_right had).symm
        have hsq_am : Squarefree (x.1 * x.2) :=
          (Nat.squarefree_mul hcop_am).mpr ⟨hsq.squarefree_of_dvd had, hmSF.2⟩
        have hprod_le : x.1 * x.2 ≤ z := calc
          x.1 * x.2 ≤ d * (z / d) := Nat.mul_le_mul ha_le hm'.2.1
          _ ≤ z := Nat.mul_div_le z d
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le⟩, hsq_am⟩
      have hinj : ∀ x ∈ P, ∀ y ∈ P, x.1 * x.2 = y.1 * y.2 → x = y := by
        intro x hx y hy heq
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        obtain ⟨hya, hym⟩ := Finset.mem_product.mp hy
        have hxad := (Nat.mem_divisors.mp hxa).1
        have hyad := (Nat.mem_divisors.mp hya).1
        have hxcop : Nat.Coprime x.2 d := (Finset.mem_filter.mp hxm).2.2
        have hycop : Nat.Coprime y.2 d := (Finset.mem_filter.mp hym).2.2
        have hgcd_x : (x.1 * x.2).gcd d = x.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel x.1 hxcop, Nat.gcd_eq_left hxad]
        have hgcd_y : (y.1 * y.2).gcd d = y.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel y.1 hycop, Nat.gcd_eq_left hyad]
        have hx1 : x.1 = y.1 := by rw [← hgcd_x, heq, hgcd_y]
        have hx1_ne : x.1 ≠ 0 := by
          have := Nat.pos_of_dvd_of_pos hxad (Nat.pos_of_ne_zero hsq.ne_zero); omega
        have hx2 : x.2 = y.2 := mul_left_cancel₀ hx1_ne (by rw [← hx1] at heq; exact heq)
        exact Prod.ext hx1 hx2
      have hterm : ∀ x ∈ P,
          (1 : ℝ) / (Nat.totient x.1 : ℝ) * ((1 : ℝ) / (Nat.totient x.2 : ℝ)) =
            (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := by
        intro x hx
        obtain ⟨ha, hm⟩ := Finset.mem_product.mp hx
        have had := (Nat.mem_divisors.mp ha).1
        have hcop_am : Nat.Coprime x.1 x.2 := ((Finset.mem_filter.mp hm).2.2.coprime_dvd_right had).symm
        rw [Nat.totient_mul hcop_am, Nat.cast_mul]
        ring
      calc ∑ x ∈ P, (1 : ℝ) / (Nat.totient x.1 : ℝ) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
          = ∑ x ∈ P, (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := Finset.sum_congr rfl hterm
        _ = ∑ g ∈ P.image (fun x => x.1 * x.2), (1 : ℝ) / (Nat.totient g : ℝ) :=
            (Finset.sum_image (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) hinj).symm
        _ ≤ ∑ g ∈ SF, (1 : ℝ) / (Nat.totient g : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro g hg
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
            exact hmaps x hx
    · simp
  -- Selberg diagonalization: for every g ∈ SF, ∑_{d ≤ z, g ∣ d} lam d / d = (-1)^ω(g) / (φ(g) * S)
  have hdiag : ∀ g ∈ SF,
      ∑ d ∈ (Finset.Icc 1 z).filter (fun d => g ∣ d), lam d / (d : ℝ) =
        (-1 : ℝ) ^ g.primeFactors.card / ((Nat.totient g : ℝ) * S) := by
    intro g hg
    have hg_mem := Finset.mem_filter.mp hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg_mem.1).1
    have hg_sq : Squarefree g := hg_mem.2
    -- Only squarefree multiples d = g * e with e ∈ SF, e ≤ z / g, Coprime e g contribute
    let Eg := SF.filter (fun e => e ≤ z / g ∧ Nat.Coprime e g)
    have hfilt_eq : ∑ d ∈ (Finset.Icc 1 z).filter (fun d => g ∣ d), lam d / (d : ℝ) =
        ∑ e ∈ Eg, lam (g * e) / ((g * e : ℕ) : ℝ) := by
      have hsub : ((Finset.Icc 1 z).filter (fun d => g ∣ d)).filter Squarefree = Eg.image (fun e => g * e) := by
        ext d
        simp only [Eg, SF, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hd1, hdz⟩, e, rfl⟩, hsq⟩
          have he1 : 1 ≤ e := Nat.pos_of_mul_pos_left (by omega : 0 < g * e)
          have hez : e ≤ z := le_trans (Nat.le_mul_of_pos_left e (by omega)) hdz
          have he_le : e ≤ z / g := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          have hcop : Nat.Coprime g e := (Nat.squarefree_mul_iff.mp hsq).1
          exact ⟨e, ⟨⟨⟨he1, hez⟩, hsq.squarefree_of_dvd (dvd_mul_left e g)⟩, he_le, hcop.symm⟩, rfl⟩
        · rintro ⟨e, ⟨⟨⟨he1, _⟩, he_sq⟩, he_le, hcop⟩, rfl⟩
          have hge_le : g * e ≤ z := calc
            g * e ≤ g * (z / g) := Nat.mul_le_mul_left g he_le
            _ ≤ z := Nat.mul_div_le z g
          exact ⟨⟨⟨by nlinarith, hge_le⟩, dvd_mul_right g e⟩, (Nat.squarefree_mul hcop.symm).mpr ⟨hg_sq, he_sq⟩⟩
      rw [← Finset.sum_filter_of_ne (p := Squarefree) (by
        intro d _ hne
        by_contra hnsq
        apply hne
        dsimp [lam]; rw [if_neg hnsq, zero_div])]
      rw [hsub, Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (by omega) hab)]
    rw [hfilt_eq]
    have hterm_e : ∀ e ∈ Eg,
        lam (g * e) / ((g * e : ℕ) : ℝ) =
          ((-1 : ℝ) ^ g.primeFactors.card / ((Nat.totient g : ℝ) * S)) *
            ∑ m ∈ SF.filter (fun m => m ≤ z / (g * e) ∧ Nat.Coprime m (g * e)),
              (-1 : ℝ) ^ e.primeFactors.card / (Nat.totient (e * m) : ℝ) := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have he_sq : Squarefree e := (Finset.mem_filter.mp he'.1).2
      have hcop_ge : Nat.Coprime g e := he'.2.2.symm
      have hsq_ge : Squarefree (g * e) := (Nat.squarefree_mul hcop_ge).mpr ⟨hg_sq, he_sq⟩
      have hge_ne : ((g * e : ℕ) : ℝ) ≠ 0 := by
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he'.1).1).1
        exact_mod_cast (by nlinarith : g * e ≠ 0)
      have hcard_ge : (g * e).primeFactors.card = g.primeFactors.card + e.primeFactors.card := by
        rw [hcop_ge.primeFactors_mul, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hpd : p ∣ g.gcd e := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
        rw [hcop_ge.gcd_eq_one] at hpd
        exact (Nat.prime_of_mem_primeFactors hp1).ne_one (Nat.eq_one_of_dvd_one hpd)
      dsimp only [lam]
      rw [if_pos hsq_ge, hcard_ge, pow_add, Nat.totient_mul hcop_ge, Nat.cast_mul, Finset.mul_sum,
          Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hcop_me : Nat.Coprime m e := (Finset.mem_filter.mp hm).2.2.coprime_dvd_right (dvd_mul_left e g)
      rw [Nat.totient_mul hcop_me.symm, Nat.cast_mul]
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have he_ne : (e : ℝ) ≠ 0 := by
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he'.1).1).1
        exact_mod_cast (by omega : e ≠ 0)
      have hphi_g_ne : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg1).ne'
      have hphi_e_ne : (Nat.totient e : ℝ) ≠ 0 := by
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he'.1).1).1
        exact_mod_cast (Nat.totient_pos.mpr he1).ne'
      have hphi_m_ne : (Nat.totient m : ℝ) ≠ 0 := by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
        exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
      have hS_ne : S ≠ 0 := hS_pos.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm_e, ← Finset.mul_sum]
    -- Reindex (e, m) by k = e * m ∈ Eg and e ∈ k.divisors
    have hinner_eq : ∑ e ∈ Eg, ∑ m ∈ SF.filter (fun m => m ≤ z / (g * e) ∧ Nat.Coprime m (g * e)),
        (-1 : ℝ) ^ e.primeFactors.card / (Nat.totient (e * m) : ℝ) = 1 := by
      have hswap : ∑ e ∈ Eg, ∑ m ∈ SF.filter (fun m => m ≤ z / (g * e) ∧ Nat.Coprime m (g * e)),
            (-1 : ℝ) ^ e.primeFactors.card / (Nat.totient (e * m) : ℝ) =
          ∑ k ∈ Eg, (1 / (Nat.totient k : ℝ)) * ∑ e ∈ k.divisors, (-1 : ℝ) ^ e.primeFactors.card := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_sigma] at hp ⊢
          obtain ⟨he, hm⟩ := hp
          have he' := Finset.mem_filter.mp he
          have heSF := Finset.mem_filter.mp he'.1
          have hm' := Finset.mem_filter.mp hm
          have hmSF := Finset.mem_filter.mp hm'.1
          have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp heSF.1).1
          have hm1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hmSF.1).1
          have hcop_me : Nat.Coprime p.2 p.1 := hm'.2.2.coprime_dvd_right (dvd_mul_left p.1 g)
          have hcop_mg : Nat.Coprime p.2 g := hm'.2.2.coprime_dvd_right (dvd_mul_right g p.1)
          have hprod_le_zg : p.1 * p.2 ≤ z / g := by
            have h1 : g * (p.1 * p.2) ≤ z := by
              calc g * (p.1 * p.2) = (g * p.1) * p.2 := by ring
                _ ≤ (g * p.1) * (z / (g * p.1)) := Nat.mul_le_mul_left _ hm'.2.1
                _ ≤ z := Nat.mul_div_le z (g * p.1)
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          have hprod_le_z : p.1 * p.2 ≤ z := le_trans hprod_le_zg (Nat.div_le_self z g)
          have hk_in_Eg : p.1 * p.2 ∈ Eg := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le_z⟩,
              (Nat.squarefree_mul hcop_me.symm).mpr ⟨heSF.2, hmSF.2⟩⟩, hprod_le_zg,
              he'.2.2.mul_left hcop_mg⟩
          exact ⟨hk_in_Eg, Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by nlinarith⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congr_arg Sigma.fst heq
          have h2 : p₁.1 = p₂.1 := congr_arg Sigma.snd heq
          have hp₁_pos : p₁.1 ≠ 0 := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).1).1).1
            omega
          have h3 : p₁.2 = p₂.2 := mul_left_cancel₀ hp₁_pos (by rw [← h2] at h1; exact h1)
          exact Sigma.ext h2 (heq_of_eq h3)
        · intro q hq
          rw [Finset.mem_sigma] at hq
          obtain ⟨hk, he_dvd⟩ := hq
          have hk' := Finset.mem_filter.mp hk
          have hkSF := Finset.mem_filter.mp hk'.1
          have hk1 : 1 ≤ q.1 := (Finset.mem_Icc.mp hkSF.1).1
          have hed := (Nat.mem_divisors.mp he_dvd).1
          let e := q.2
          let m := q.1 / q.2
          have hem : e * m = q.1 := Nat.mul_div_cancel' hed
          have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
          have hm1 : 1 ≤ m := by
            have : e ≤ q.1 := Nat.le_of_dvd (by omega) hed
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using this)
          have hcop_em : Nat.Coprime e m := by
            have hsq : Squarefree (e * m) := by rw [hem]; exact hkSF.2
            exact (Nat.squarefree_mul_iff.mp hsq).1
          have he_in_Eg : e ∈ Eg := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1,
              le_trans (Nat.le_of_dvd (by omega) hed) (Finset.mem_Icc.mp hkSF.1).2⟩,
              hkSF.2.squarefree_of_dvd hed⟩,
              le_trans (Nat.le_of_dvd (by omega) hed) hk'.2.1,
              hk'.2.2.coprime_dvd_left hed⟩
          have hm_in : m ∈ SF.filter (fun m => m ≤ z / (g * e) ∧ Nat.Coprime m (g * e)) := by
            have hmd : m ∣ q.1 := Nat.div_dvd_of_dvd hed
            have hm_le : m ≤ z / (g * e) := by
              have h1 : (g * e) * m ≤ z := by
                calc (g * e) * m = g * (e * m) := by ring
                  _ = g * q.1 := by rw [hem]
                  _ ≤ g * (z / g) := Nat.mul_le_mul_left g hk'.2.1
                  _ ≤ z := Nat.mul_div_le z g
              exact (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by linarith)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1,
              le_trans (Nat.le_of_dvd (by omega) hmd) (Finset.mem_Icc.mp hkSF.1).2⟩,
              hkSF.2.squarefree_of_dvd hmd⟩, hm_le,
              (hk'.2.2.coprime_dvd_left hmd).mul_right hcop_em.symm⟩
          exact ⟨⟨e, m⟩, Finset.mem_sigma.mpr ⟨he_in_Eg, hm_in⟩, Sigma.ext hem (heq_of_eq rfl)⟩
        · intro p _; ring
      rw [hswap]
      have h1_in_Eg : 1 ∈ Eg := Finset.mem_filter.mpr ⟨h1_in_SF,
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (Finset.mem_Icc.mp hg_mem.1).2),
        Nat.coprime_one_left g⟩
      have hterm_k : ∀ k ∈ Eg,
          (1 / (Nat.totient k : ℝ)) * (∑ e ∈ k.divisors, (-1 : ℝ) ^ e.primeFactors.card) =
            if k = 1 then 1 else 0 := by
        intro k hk
        have hk_sq : Squarefree k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        rw [mobius_sum_divisors_of_squarefree hk_sq]
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_congr rfl hterm_k, Finset.sum_ite_eq' Eg 1, if_pos h1_in_Eg]
    rw [hinner_eq, mul_one]
  -- Quadratic form = 1 / S
  have hqf : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
      lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / S := by
    have hstep1 : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          ∑ g ∈ SF, if g ∣ d₁ ∧ g ∣ d₂ then
            (Nat.totient g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      by_cases hsq1 : Squarefree d₁
      · have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
        have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
        have hgcd_pos : 0 < d₁.gcd d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
        have hlcm_eq : ((d₁.gcd d₂ : ℝ) * (d₁.lcm d₂ : ℝ)) = (d₁ : ℝ) * (d₂ : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
        have hlcm_ne : (d₁.lcm d₂ : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.lcm_pos hd1_pos hd2_pos).ne'
        have hd1_ne : (d₁ : ℝ) ≠ 0 := by positivity
        have hd2_ne : (d₂ : ℝ) ≠ 0 := by positivity
        have hratio : lam d₁ * lam d₂ / (d₁.lcm d₂ : ℝ) =
            (d₁.gcd d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) := by
          have : (1 : ℝ) / (d₁.lcm d₂ : ℝ) = (d₁.gcd d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
            rw [div_eq_div_iff hlcm_ne (mul_ne_zero hd1_ne hd2_ne)]; linarith
          calc lam d₁ * lam d₂ / (d₁.lcm d₂ : ℝ)
              = lam d₁ * lam d₂ * ((1 : ℝ) / (d₁.lcm d₂ : ℝ)) := by ring
            _ = lam d₁ * lam d₂ * ((d₁.gcd d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by rw [this]
            _ = (d₁.gcd d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) := by ring
        rw [hratio, ← Finset.sum_filter]
        have hfilt_gcd : SF.filter (fun g => g ∣ d₁ ∧ g ∣ d₂) = (d₁.gcd d₂).divisors := by
          ext g
          simp only [SF, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
          · rintro ⟨hg_dvd, _⟩
            have hg1 : g ∣ d₁ := dvd_trans hg_dvd (Nat.gcd_dvd_left d₁ d₂)
            have hg2 : g ∣ d₂ := dvd_trans hg_dvd (Nat.gcd_dvd_right d₁ d₂)
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hg1 hd1_pos,
              le_trans (Nat.le_of_dvd hd1_pos hg1) (Finset.mem_Icc.mp hd₁).2⟩,
              hsq1.squarefree_of_dvd hg1⟩, hg1, hg2⟩
        rw [hfilt_gcd, ← Finset.sum_mul, ← Finset.sum_mul]
        have htot_sum : ∑ g ∈ (d₁.gcd d₂).divisors, (Nat.totient g : ℝ) = (d₁.gcd d₂ : ℝ) := by
          exact_mod_cast Nat.sum_totient (d₁.gcd d₂)
        rw [htot_sum]
      · have hl0 : lam d₁ = 0 := by dsimp [lam]; rw [if_neg hsq1]
        simp [hl0]
    calc ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            ∑ g ∈ SF, if g ∣ d₁ ∧ g ∣ d₂ then
              (Nat.totient g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ => hstep1 d₁ hd₁ d₂ hd₂))
      _ = ∑ g ∈ SF, ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            if g ∣ d₁ ∧ g ∣ d₂ then
              (Nat.totient g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
          rw [Finset.sum_comm]
          have h1 : ∀ d₂ ∈ Finset.Icc 1 z,
              ∑ d₁ ∈ Finset.Icc 1 z, ∑ g ∈ SF,
                (if g ∣ d₁ ∧ g ∣ d₂ then (Nat.totient g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) =
              ∑ g ∈ SF, ∑ d₁ ∈ Finset.Icc 1 z,
                (if g ∣ d₁ ∧ g ∣ d₂ then (Nat.totient g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) :=
            fun d₂ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = ∑ g ∈ SF, (Nat.totient g : ℝ) *
            (∑ d ∈ (Finset.Icc 1 z).filter (fun d => g ∣ d), lam d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun d₁ _ => ?_)
          by_cases hgd1 : g ∣ d₁
          · rw [if_pos hgd1]
            refine Finset.sum_congr rfl (fun d₂ _ => ?_)
            by_cases hgd2 : g ∣ d₂ <;> simp [hgd1, hgd2] <;> ring
          · rw [if_neg hgd1]
            refine Finset.sum_eq_zero (fun d₂ _ => by simp [hgd1])
      _ = ∑ g ∈ SF, (Nat.totient g : ℝ) *
            ((-1 : ℝ) ^ g.primeFactors.card / ((Nat.totient g : ℝ) * S)) ^ 2 :=
          Finset.sum_congr rfl (fun g hg => by rw [hdiag g hg])
      _ = (1 / S ^ 2) * ∑ g ∈ SF, (1 : ℝ) / (Nat.totient g : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
          have hphi_ne : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg1).ne'
          have hsign : ((-1 : ℝ) ^ g.primeFactors.card) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, hsign, mul_pow]
          field_simp
      _ = (1 / S ^ 2) * S := rfl
      _ = 1 / S := by field_simp
  -- Pointwise Selberg upper bound for n ∈ Ioc A B
  have hpt : ∀ n ∈ Finset.Ioc A B,
      (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) ≤
        (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), lam d) ^ 2 := by
    intro n hn
    split_ifs with hrough
    · have hfilt1 : (Finset.Icc 1 z).filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd1, hdz⟩, hdn⟩
          by_contra hne1
          have hmf_pr := Nat.minFac_prime hne1
          have hmf_dvd := dvd_trans (Nat.minFac_dvd d) hdn
          have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hmf_mem : d.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hmf_pr, hmf_dvd, hn0⟩
          have hgt := hrough d.minFac hmf_mem
          have hle := Nat.minFac_le (by omega : 0 < d)
          omega
        · rintro rfl
          exact ⟨⟨le_refl 1, by omega⟩, one_dvd n⟩
      rw [hfilt1, Finset.sum_singleton, hlam1]; norm_num
    · exact sq_nonneg _
  -- Sum over n ∈ Ioc A B and swap sums
  have hcard_eq : (((Finset.Ioc A B).filter (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) =
      ∑ n ∈ Finset.Ioc A B, if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_eq]
  have hswap_sq : ∑ n ∈ Finset.Ioc A B, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ * (((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Ioc A B,
        (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), lam d) ^ 2 =
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      by_cases hd1 : d₁ ∣ n
      · rw [if_pos hd1]
        refine Finset.sum_congr rfl (fun d₂ _ => ?_)
        by_cases hd2 : d₂ ∣ n <;> simp [Nat.lcm_dvd_iff, hd1, hd2]
      · rw [if_neg hd1]
        refine (Finset.sum_eq_zero (fun d₂ _ => ?_)).symm
        simp [Nat.lcm_dvd_iff, hd1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ n ∈ Finset.Ioc A B, (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0)
      ≤ ∑ n ∈ Finset.Ioc A B, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ n), lam d) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ * (((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := hswap_sq
    _ = ((B - A : ℕ) : ℝ) * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ * ((((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            ((B - A : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun d₁ _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun d₂ _ => by ring)
    _ ≤ ((B - A : ℕ) : ℝ) * (1 / S) +
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, (1 : ℝ) := by
        rw [hqf]
        apply add_le_add le_rfl
        refine Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => ?_))
        have h1 : |lam d₁| ≤ 1 := hlam_abs d₁ hd₁
        have h2 : |lam d₂| ≤ 1 := hlam_abs d₂ hd₂
        have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ :=
          Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
        have h3 := card_Ioc_multiples_error A B (Nat.lcm d₁ d₂) hAB hlcm_pos
        calc lam d₁ * lam d₂ * ((((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              ((B - A : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
            ≤ |lam d₁ * lam d₂ * ((((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              ((B - A : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| := le_abs_self _
          _ = |lam d₁| * |lam d₂| * |((((Finset.Ioc A B).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              ((B - A : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * 1 * 1 := by
              have h12 : |lam d₁| * |lam d₂| ≤ 1 * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
              exact mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
    _ ≤ ((B - A : ℕ) : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2 := by
        have hterm1 : ((B - A : ℕ) : ℝ) * (1 / S) ≤ ((B - A : ℕ) : ℝ) / Real.log (z : ℝ) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogz_pos hS_ge_log
        have hterm2 : ∑ _d₁ ∈ Finset.Icc 1 z, ∑ _d₂ ∈ Finset.Icc 1 z, (1 : ℝ) = (z : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          ring
        linarith
