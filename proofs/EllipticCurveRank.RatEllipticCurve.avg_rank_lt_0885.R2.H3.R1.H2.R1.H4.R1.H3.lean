import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H3

open Finset Polynomial
open scoped Classical nonZeroDivisors

section Combinatorial

lemma card_le_of_separated_in_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (a L δ : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hmem : ∀ x ∈ s, a ≤ f x ∧ f x ≤ a + L)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ < |f x - f y|) :
    (s.card : ℝ) ≤ L / δ + 1 := by
  let g : α → ℕ := fun x => Nat.floor ((f x - a) / δ)
  have hinj : Set.InjOn g (s : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hx0 : 0 ≤ (f x - a) / δ := div_nonneg (sub_nonneg.mpr (hmem x hx).1) hδ.le
    have hy0 : 0 ≤ (f y - a) / δ := div_nonneg (sub_nonneg.mpr (hmem y hy).1) hδ.le
    have hx1 : (g x : ℝ) ≤ (f x - a) / δ := Nat.floor_le hx0
    have hx2 : (f x - a) / δ < (g x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy1 : (g y : ℝ) ≤ (f y - a) / δ := Nat.floor_le hy0
    have hy2 : (f y - a) / δ < (g y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge : (g x : ℝ) = (g y : ℝ) := by exact_mod_cast hxy
    have habs : |(f x - a) / δ - (f y - a) / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hdiff : |(f x - a) / δ - (f y - a) / δ| = |f x - f y| / δ := by
      rw [← sub_div, show (f x - a) - (f y - a) = f x - f y by ring, abs_div, abs_of_pos hδ]
    rw [hdiff, div_lt_one hδ] at habs
    linarith [hsep x hx y hy hne]
  have himg : s.image g ⊆ Finset.range (Nat.floor (L / δ) + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (by linarith [(hmem x hx).2]) hδ.le
  have hcard : s.card ≤ Nat.floor (L / δ) + 1 := by
    calc s.card = (s.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Nat.floor (L / δ) + 1)).card := Finset.card_le_card himg
      _ = Nat.floor (L / δ) + 1 := Finset.card_range _
  have hcast : (s.card : ℝ) ≤ (Nat.floor (L / δ) : ℝ) + 1 := by exact_mod_cast hcard
  have hfl : (Nat.floor (L / δ) : ℝ) ≤ L / δ := Nat.floor_le (div_nonneg hL hδ.le)
  linarith

lemma harmonic_sum_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hk1_pos.ne']
      ring
    rw [hsub] at hlog
    linarith

lemma sum_card_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    ((∑ n ∈ Finset.Icc 1 M, n.divisors.card : ℕ) : ℝ) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hswap : ∑ n ∈ Finset.Icc 1 M, n.divisors.card ≤ ∑ j ∈ Finset.Icc 1 M, M / j := by
    have h1 : ∀ n ∈ Finset.Icc 1 M,
        n.divisors.card = ∑ j ∈ Finset.Icc 1 M, if j ∣ n then 1 else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        have hjpos : 1 ≤ j := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hjle : j ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨hjpos, hjle.trans hnM⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let s := (Finset.Icc 1 M).filter (fun n => j ∣ n)
    have hinj : Set.InjOn (fun n => n / j) (s : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have hda : j ∣ a := (Finset.mem_filter.mp ha).2
      have hdb : j ∣ b := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    have himg : s.image (fun n => n / j) ⊆ Finset.Icc 1 (M / j) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hdn := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      · exact Nat.div_le_div_right hnI.2
    calc s.card = (s.image (fun n => n / j)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (M / j)).card := Finset.card_le_card himg
      _ = M / j := by simp
  have hcast : ((∑ n ∈ Finset.Icc 1 M, n.divisors.card : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 M, ((M / j : ℕ) : ℝ) := by
    exact_mod_cast hswap
  have hdiv : ∑ j ∈ Finset.Icc 1 M, ((M / j : ℕ) : ℝ) ≤
      (M : ℝ) * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ((M / j : ℕ) : ℝ) ≤ (M : ℝ) / (j : ℝ) := Nat.cast_div_le
      _ = (M : ℝ) * ((1 : ℝ) / (j : ℝ)) := by ring
  have hharm := harmonic_sum_le M hM
  calc ((∑ n ∈ Finset.Icc 1 M, n.divisors.card : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 M, ((M / j : ℕ) : ℝ) := hcast
    _ ≤ (M : ℝ) * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := hdiv
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg M)

lemma exp_add_exp_neg_le_seven_thirds {x : ℝ} (hx : |x| ≤ 1 / 4) :
    Real.exp x + Real.exp (-x) ≤ 7 / 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → Real.exp t + Real.exp (-t) ≤ 7 / 3 := by
    intro t ht0 ht4
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (3 / 4 : ℝ) ≤ Real.exp (-t) := by
      have := Real.add_one_le_exp (-t)
      linarith
    have h3 : Real.exp t ≤ 4 / 3 := by
      rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
      have hpos : (0 : ℝ) < 3 / 4 := by norm_num
      have := inv_anti₀ hpos h2
      norm_num at this
      exact this
    linarith
  rcases le_total 0 x with hx0 | hx0
  · exact hnonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · have := hnonneg (-x) (by linarith) (by rwa [abs_of_nonpos hx0] at hx)
    rw [neg_neg, add_comm] at this
    exact this

lemma log_eight_lt_three : Real.log 8 < 3 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : (8 : ℝ) < Real.exp 3 := by
    have h3 : (2 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3
  have h3 := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at h3

lemma nat_card_le_one_of_subsingleton {α : Type*} (h : Subsingleton α) : Nat.card α ≤ 1 := by
  have hinj : Function.Injective (fun _ : α => ()) := fun _ _ _ => h.elim _ _
  have := Nat.card_le_card_of_injective (fun _ : α => ()) hinj
  simpa using this

end Combinatorial

section IdealCounting

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]
  [CharZero S]

omit [CharZero S] in
lemma prime_ideal_absNorm_prime_pow {P : Ideal S} (hP : Prime P) :
    ∃ (q f : ℕ), 0 < f ∧ (q : S) ∈ P ∧ q.Prime ∧ P.absNorm = q ^ f := by
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  have : P.IsMaximal := this.isMaximal hP.ne_zero
  exact Ideal.exists_prime_and_absNorm_eq_pow P

omit [CharZero S] in
lemma one_lt_absNorm_of_prime {P : Ideal S} (hP : Prime P) : 1 < P.absNorm := by
  obtain ⟨q, f, hf, _, hq, hnorm⟩ := prime_ideal_absNorm_prime_pow hP
  rw [hnorm]
  exact one_lt_pow₀ hq.one_lt (by omega)

omit [Module.Finite ℤ S] [CharZero S] in
lemma multiset_pow_le_prod_absNorm (p : ℕ) (M : Multiset (Ideal S))
    (hge : ∀ Q ∈ M, p ≤ Q.absNorm) :
    p ^ M.card ≤ (M.map Ideal.absNorm).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons Q t ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact Nat.mul_le_mul (hge Q (Multiset.mem_cons_self Q t))
      (ih fun R hR => hge R (Multiset.mem_cons_of_mem hR))

omit [Module.Finite ℤ S] [CharZero S] in
lemma multiset_prod_absNorm_eq_pow (p : ℕ) (M : Multiset (Ideal S))
    (hall : ∀ P ∈ M, ∃ f : ℕ, P.absNorm = p ^ f) :
    ∃ r : ℕ, M.prod.absNorm = p ^ r := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons P t ih =>
    obtain ⟨f, hf⟩ := hall P (Multiset.mem_cons_self P t)
    obtain ⟨r, hr⟩ := ih fun Q hQ => hall Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨f + r, by rw [Multiset.prod_cons, map_mul, hf, hr, pow_add]⟩

omit [Module.Finite ℤ S] [CharZero S] in
lemma multiset_prod_absNorm_coprime (p : ℕ) (M : Multiset (Ideal S))
    (hall : ∀ P ∈ M, Nat.Coprime p P.absNorm) :
    Nat.Coprime p M.prod.absNorm := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons P t ih =>
    rw [Multiset.prod_cons, map_mul]
    exact (hall P (Multiset.mem_cons_self P t)).mul_right
      (ih fun Q hQ => hall Q (Multiset.mem_cons_of_mem hQ))

lemma card_ideals_absNorm_prime_pow (hrank : Module.finrank ℤ S = 2)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {I : Ideal S // I.absNorm = p ^ k} ≤ k + 1 := by
  let Ip : Ideal S := Ideal.span {(p : S)}
  have hIp_norm : Ip.absNorm = p ^ 2 := by
    rw [Ideal.absNorm_span_natCast, hrank]
  have hIp_ne : Ip ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hIp_norm
    exact pow_ne_zero 2 hp.ne_zero hIp_norm.symm
  let L : Multiset (Ideal S) := UniqueFactorizationMonoid.normalizedFactors Ip
  have hL_prod : L.prod = Ip := Ideal.prod_normalizedFactors_eq_self hIp_ne
  have hL_norm : (L.map Ideal.absNorm).prod = p ^ 2 := by
    rw [← map_multiset_prod Ideal.absNorm L, hL_prod, hIp_norm]
  have hQ_ge : ∀ Q ∈ L, p ≤ Q.absNorm := by
    intro Q hQ
    have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ1 : 1 < Q.absNorm := one_lt_absNorm_of_prime hQp
    have hQdvd : Q.absNorm ∣ p ^ 2 := by
      rw [← hL_norm]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem Ideal.absNorm hQ)
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hQdvd
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, pow_zero] at hm
      omega
    rw [hm]
    exact Nat.le_self_pow (by omega) p
  have hL_card_le2 : L.card ≤ 2 := by
    by_contra hgt
    have hpow := multiset_pow_le_prod_absNorm p L hQ_ge
    rw [hL_norm] at hpow
    have hlt : p ^ 2 < p ^ L.card := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hL_card_pos : 1 ≤ L.card := by
    by_contra h0
    have hL0 : L = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hL0] at hL_norm
    simp at hL_norm
    have := hp.two_le
    nlinarith
  have hmem_L : ∀ (I : Ideal S), I.absNorm = p ^ k →
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P ∈ L := by
    intro I hI P hP
    have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hPdvdI : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hPnorm_dvd : P.absNorm ∣ p ^ k := by
      rw [← hI]
      exact map_dvd Ideal.absNorm hPdvdI
    obtain ⟨q, f, hf, hqP, hq, hqnorm⟩ := prime_ideal_absNorm_prime_pow hPp
    have hq_eq : q = p := by
      have hqdvd : q ∣ p ^ k := (dvd_pow_self q (by omega)).trans (hqnorm ▸ hPnorm_dvd)
      have hqdvd_p : q ∣ p := hq.dvd_of_dvd_pow hqdvd
      exact (hp.eq_one_or_self_of_dvd q hqdvd_p).resolve_left hq.ne_one
    have hpP : (p : S) ∈ P := hq_eq ▸ hqP
    have hIp_le : Ip ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpP
    have hPdvdIp : P ∣ Ip := Ideal.dvd_iff_le.mpr hIp_le
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hPp.ne_zero hIp_ne).mp hPdvdIp
    have hP_in_self : P ∈ UniqueFactorizationMonoid.normalizedFactors P := by
      have hnf := UniqueFactorizationMonoid.normalizedFactors_irreducible hPp.irreducible
      have hnormP : normalize P = P := associated_iff_eq.mp (normalize_associated P)
      rw [hnf, hnormP]
      exact Multiset.mem_singleton_self P
    exact Multiset.mem_of_le hle hP_in_self
  have hcase : L.card = 1 ∨ L.card = 2 := by omega
  rcases hcase with hL1 | hL2
  · obtain ⟨P₁, hL_eq⟩ := Multiset.card_eq_one.mp hL1
    have hP₁_norm : P₁.absNorm = p ^ 2 := by
      rw [hL_eq, Multiset.map_singleton, Multiset.prod_singleton] at hL_norm
      exact hL_norm
    have hsub : Subsingleton {I : Ideal S // I.absNorm = p ^ k} := by
      constructor
      rintro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩
      refine Subtype.ext ?_
      have h1 : ∀ (I : Ideal S), I.absNorm = p ^ k →
          I = P₁ ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by
        intro I hI
        have hI_ne : I ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.absNorm_bot] at hI
          exact pow_ne_zero k hp.ne_zero hI.symm
        have hall : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P = P₁ := by
          intro P hP
          have hmem := hmem_L I hI P hP
          rw [hL_eq, Multiset.mem_singleton] at hmem
          exact hmem
        have hM_eq : UniqueFactorizationMonoid.normalizedFactors I =
            Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P₁ :=
          Multiset.eq_replicate_card.mpr hall
        calc I = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
              (Ideal.prod_normalizedFactors_eq_self hI_ne).symm
          _ = (Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P₁).prod :=
              congrArg Multiset.prod hM_eq
          _ = P₁ ^ (UniqueFactorizationMonoid.normalizedFactors I).card := Multiset.prod_replicate _ _
      have heq1 := h1 I₁ hI₁
      have heq2 := h1 I₂ hI₂
      have hc1 : 2 * (UniqueFactorizationMonoid.normalizedFactors I₁).card = k := by
        have := congrArg Ideal.absNorm heq1
        rw [hI₁, map_pow, hP₁_norm, ← pow_mul] at this
        exact (Nat.pow_right_injective hp.two_le this).symm
      have hc2 : 2 * (UniqueFactorizationMonoid.normalizedFactors I₂).card = k := by
        have := congrArg Ideal.absNorm heq2
        rw [hI₂, map_pow, hP₁_norm, ← pow_mul] at this
        exact (Nat.pow_right_injective hp.two_le this).symm
      have hc : (UniqueFactorizationMonoid.normalizedFactors I₁).card =
          (UniqueFactorizationMonoid.normalizedFactors I₂).card := by omega
      dsimp only
      rw [heq1, heq2, hc]
    exact (nat_card_le_one_of_subsingleton hsub).trans (by omega)
  · obtain ⟨P₁, P₂, hL_eq⟩ := Multiset.card_eq_two.mp hL2
    have hP12_norm : P₁.absNorm * P₂.absNorm = p ^ 2 := by
      rw [hL_eq] at hL_norm
      simpa using hL_norm
    have hP₁_ge : p ≤ P₁.absNorm := hQ_ge P₁ (by rw [hL_eq]; simp)
    have hP₂_ge : p ≤ P₂.absNorm := hQ_ge P₂ (by rw [hL_eq]; simp)
    have hp_sq : p * p = p ^ 2 := (sq p).symm
    have hP₁_eq : P₁.absNorm = p := by
      have h1 : P₁.absNorm * p ≤ P₁.absNorm * P₂.absNorm := Nat.mul_le_mul_left _ hP₂_ge
      rw [hP12_norm, ← hp_sq] at h1
      have h2 : P₁.absNorm ≤ p := Nat.le_of_mul_le_mul_right h1 hp.pos
      omega
    have hP₂_eq : P₂.absNorm = p := by
      rw [hP₁_eq, ← hp_sq] at hP12_norm
      exact Nat.eq_of_mul_eq_mul_left hp.pos hP12_norm
    let f : Fin (k + 1) → Ideal S := fun a => P₁ ^ (a : ℕ) * P₂ ^ (k - (a : ℕ))
    have hsurj : ∀ I : {I : Ideal S // I.absNorm = p ^ k}, ∃ a : Fin (k + 1), f a = I.1 := by
      rintro ⟨I, hI⟩
      have hI_ne : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hI
        exact pow_ne_zero k hp.ne_zero hI.symm
      let M := UniqueFactorizationMonoid.normalizedFactors I
      let M1 := M.filter (fun P => P = P₁)
      let M2 := M.filter (fun P => P ≠ P₁)
      have hM_split : M1 + M2 = M := Multiset.filter_add_not (fun P => P = P₁) M
      have hM1 : M1 = Multiset.replicate M1.card P₁ :=
        Multiset.eq_replicate_card.mpr fun P hP => (Multiset.mem_filter.mp hP).2
      have hM2 : M2 = Multiset.replicate M2.card P₂ := by
        refine Multiset.eq_replicate_card.mpr fun P hP => ?_
        obtain ⟨hPM, hPne⟩ := Multiset.mem_filter.mp hP
        have hmem := hmem_L I hI P hPM
        rw [hL_eq] at hmem
        rcases Multiset.mem_cons.mp hmem with rfl | hmem'
        · exact absurd rfl hPne
        · exact Multiset.mem_singleton.mp hmem'
      have hI_eq : I = P₁ ^ M1.card * P₂ ^ M2.card := by
        calc I = M.prod := (Ideal.prod_normalizedFactors_eq_self hI_ne).symm
          _ = (M1 + M2).prod := by rw [hM_split]
          _ = M1.prod * M2.prod := Multiset.prod_add _ _
          _ = (Multiset.replicate M1.card P₁).prod * (Multiset.replicate M2.card P₂).prod :=
              congrArg₂ (· * ·) (congrArg Multiset.prod hM1) (congrArg Multiset.prod hM2)
          _ = P₁ ^ M1.card * P₂ ^ M2.card := by rw [Multiset.prod_replicate, Multiset.prod_replicate]
      have hsum : M1.card + M2.card = k := by
        have := congrArg Ideal.absNorm hI_eq
        rw [hI, map_mul, map_pow, map_pow, hP₁_eq, hP₂_eq, ← pow_add] at this
        exact (Nat.pow_right_injective hp.two_le this).symm
      refine ⟨⟨M1.card, by omega⟩, ?_⟩
      dsimp only [f]
      rw [show k - M1.card = M2.card by omega, ← hI_eq]
    have : Finite {I : Ideal S // I.absNorm = p ^ k} :=
      (Ideal.finite_setOfPred_absNorm_eq (S := S) (p ^ k)).to_subtype
    let g : {I : Ideal S // I.absNorm = p ^ k} → Fin (k + 1) := fun I => (hsurj I).choose
    have hginj : Function.Injective g := by
      intro I₁ I₂ hg
      refine Subtype.ext ?_
      rw [← (hsurj I₁).choose_spec, ← (hsurj I₂).choose_spec]
      exact congrArg f hg
    have hle := Nat.card_le_card_of_injective g hginj
    simpa using hle

lemma card_ideals_absNorm_eq (hrank : Module.finrank ℤ S = 2) :
    ∀ n : ℕ, 1 ≤ n → Nat.card {I : Ideal S // I.absNorm = n} ≤ n.divisors.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      have hsub : Subsingleton {I : Ideal S // I.absNorm = 1} := by
        constructor
        rintro ⟨I₁, h1⟩ ⟨I₂, h2⟩
        refine Subtype.ext ?_
        dsimp only
        rw [Ideal.absNorm_eq_one_iff.mp h1, Ideal.absNorm_eq_one_iff.mp h2]
      have hle : Nat.card {I : Ideal S // I.absNorm = 1} ≤ 1 :=
        nat_card_le_one_of_subsingleton hsub
      exact hle.trans (by decide)
    · have hgt1 : 1 < n := by omega
      let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let k : ℕ := n.factorization p
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m : ℕ := n / p ^ k
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hp_ndvd_m : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ n := by
          rcases hpm with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hn_eq, ht, pow_succ]
          ring
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hdiv_mul : n.divisors.card = (k + 1) * m.divisors.card := by
        rw [hn_eq, hcop.card_divisors_mul, Nat.divisors_prime_pow hp]
        simp
      have : Finite {I : Ideal S // I.absNorm = p ^ k} :=
        (Ideal.finite_setOfPred_absNorm_eq (S := S) (p ^ k)).to_subtype
      have : Finite {I : Ideal S // I.absNorm = m} :=
        (Ideal.finite_setOfPred_absNorm_eq (S := S) m).to_subtype
      have hsplit : ∀ I : {I : Ideal S // I.absNorm = n},
          ∃ (I₁ : {I : Ideal S // I.absNorm = p ^ k}) (I₂ : {I : Ideal S // I.absNorm = m}),
            I.1 = I₁.1 * I₂.1 := by
        rintro ⟨I, hI⟩
        have hI_ne : I ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.absNorm_bot] at hI
          omega
        let M := UniqueFactorizationMonoid.normalizedFactors I
        let M1 := M.filter (fun P => p ∣ P.absNorm)
        let M2 := M.filter (fun P => ¬ p ∣ P.absNorm)
        have hM_split : M1 + M2 = M := Multiset.filter_add_not (fun P => p ∣ P.absNorm) M
        have hI_mul : I = M1.prod * M2.prod := by
          calc I = M.prod := (Ideal.prod_normalizedFactors_eq_self hI_ne).symm
            _ = (M1 + M2).prod := by rw [hM_split]
            _ = M1.prod * M2.prod := Multiset.prod_add _ _
        have h1_pow : ∃ r : ℕ, M1.prod.absNorm = p ^ r := by
          refine multiset_prod_absNorm_eq_pow p M1 fun P hP => ?_
          obtain ⟨hPM, hpP⟩ := Multiset.mem_filter.mp hP
          have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPM
          obtain ⟨q, f, hf, _, hq, hqnorm⟩ := prime_ideal_absNorm_prime_pow hPp
          have hqeq : q = p := by
            rw [hqnorm] at hpP
            have := hp.dvd_of_dvd_pow hpP
            exact ((hq.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one).symm
          exact ⟨f, hqeq ▸ hqnorm⟩
        have h2_cop : Nat.Coprime p M2.prod.absNorm :=
          multiset_prod_absNorm_coprime p M2 fun P hP =>
            hp.coprime_iff_not_dvd.mpr (Multiset.mem_filter.mp hP).2
        obtain ⟨r, hr⟩ := h1_pow
        have hprod_eq : p ^ r * M2.prod.absNorm = p ^ k * m := by
          rw [← hr, ← map_mul, ← hI_mul, hI, hn_eq]
        have hr_eq : r = k := by
          have hM2_ne : M2.prod.absNorm ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hprod_eq
            exact mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega) hprod_eq.symm
          have h1 : (p ^ r * M2.prod.absNorm).factorization p = r := by
            rw [Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hM2_ne, Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp h2_cop), add_zero]
          have h2 : (p ^ k * m).factorization p = k := by
            rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega), Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, add_zero]
          rw [← h1, hprod_eq, h2]
        have h1_eq : M1.prod.absNorm = p ^ k := by rw [hr, hr_eq]
        have h2_eq : M2.prod.absNorm = m := by
          rw [hr_eq] at hprod_eq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hprod_eq
        exact ⟨⟨M1.prod, h1_eq⟩, ⟨M2.prod, h2_eq⟩, hI_mul⟩
      let φ : {I : Ideal S // I.absNorm = n} →
          {I : Ideal S // I.absNorm = p ^ k} × {I : Ideal S // I.absNorm = m} :=
        fun I => ((hsplit I).choose, (hsplit I).choose_spec.choose)
      have hφ_inj : Function.Injective φ := by
        intro I₁ I₂ h
        have h1 : (φ I₁).1 = (φ I₂).1 := congrArg Prod.fst h
        have h2 : (φ I₁).2 = (φ I₂).2 := congrArg Prod.snd h
        refine Subtype.ext ?_
        rw [(hsplit I₁).choose_spec.choose_spec, (hsplit I₂).choose_spec.choose_spec]
        exact congrArg₂ (· * ·) (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      calc Nat.card {I : Ideal S // I.absNorm = n}
          ≤ Nat.card ({I : Ideal S // I.absNorm = p ^ k} × {I : Ideal S // I.absNorm = m}) :=
            Nat.card_le_card_of_injective φ hφ_inj
        _ = Nat.card {I : Ideal S // I.absNorm = p ^ k} * Nat.card {I : Ideal S // I.absNorm = m} :=
            Nat.card_prod _ _
        _ ≤ (k + 1) * m.divisors.card :=
            Nat.mul_le_mul (card_ideals_absNorm_prime_pow hrank hp k) (ih m hm_lt hm_pos)
        _ = n.divisors.card := hdiv_mul.symm

lemma card_ideals_absNorm_le (hrank : Module.finrank ℤ S = 2) (M : ℕ) (hM : 1 ≤ M) :
    (Nat.card {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M} : ℝ) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have : Finite {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M} :=
    (Ideal.finite_setOfPred_absNorm_le₀ (S := S) M).to_subtype
  let _ : Fintype {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M} := Fintype.ofFinite _
  have hcard_le : Nat.card {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M} ≤
      ∑ n ∈ Finset.Icc 1 M, n.divisors.card := by
    rw [Nat.card_eq_fintype_card]
    let fiber : ℕ → Finset {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M} :=
      fun n => Finset.univ.filter (fun I => (I.1 : Ideal S).absNorm = n)
    have hcov : (Finset.univ : Finset {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M}) ⊆
        (Finset.Icc 1 M).biUnion fiber := by
      intro I _
      rw [Finset.mem_biUnion]
      refine ⟨(I.1 : Ideal S).absNorm, Finset.mem_Icc.mpr ⟨?_, I.2⟩, ?_⟩
      · exact Ideal.absNorm_pos_of_nonZeroDivisors I.1
      · simp [fiber]
    calc Fintype.card {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M}
        = (Finset.univ : Finset {I : (Ideal S)⁰ // (I : Ideal S).absNorm ≤ M}).card := rfl
      _ ≤ ((Finset.Icc 1 M).biUnion fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (fiber n).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.Icc 1 M, n.divisors.card := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have : Finite {I : Ideal S // I.absNorm = n} :=
            (Ideal.finite_setOfPred_absNorm_eq (S := S) n).to_subtype
          let g : (fiber n) → {I : Ideal S // I.absNorm = n} :=
            fun x => ⟨(x.1.1 : Ideal S), (Finset.mem_filter.mp x.2).2⟩
          have hginj : Function.Injective g := by
            intro x y hxy
            have hval : (x.1.1 : Ideal S) = (y.1.1 : Ideal S) :=
              congrArg (fun z : {I : Ideal S // I.absNorm = n} => z.1) hxy
            exact Subtype.ext (Subtype.ext (Subtype.ext hval))
          calc (fiber n).card = Nat.card (fiber n) := by simp
            _ ≤ Nat.card {I : Ideal S // I.absNorm = n} := Nat.card_le_card_of_injective g hginj
            _ ≤ n.divisors.card := card_ideals_absNorm_eq hrank n hn1
  exact (Nat.cast_le.mpr hcard_le).trans (sum_card_divisors_le M hM)

end IdealCounting

section QuadraticField

private noncomputable abbrev quadPoly (d : ℤ) : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.C (d : ℚ)

lemma quadPoly_monic (d : ℤ) : (quadPoly d).Monic := by
  unfold quadPoly
  exact Polynomial.monic_X_pow_sub_C (d : ℚ) (by decide)

lemma quadPoly_natDegree (d : ℤ) : (quadPoly d).natDegree = 2 := by
  unfold quadPoly
  exact Polynomial.natDegree_X_pow_sub_C

lemma quadPoly_irreducible {d : ℤ} (hd : Squarefree d) (hd1 : 1 < d) :
    Irreducible (quadPoly d) := by
  have hmon : (quadPoly d).Monic := quadPoly_monic d
  have hdeg : (quadPoly d).degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, quadPoly_natDegree]
    rfl
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have h0 := Polynomial.degree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    norm_num at h0
  · by_contra hboth
    push Not at hboth
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hmon.ne_zero hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hmon.ne_zero hgh
    have hg1 : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      have hne : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
      exact hboth.1 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    have hh1 : 1 ≤ h.natDegree := by
      by_contra hlt
      have h0 : h.natDegree = 0 := by omega
      have hne : h.coeff 0 ≠ 0 := by
        intro hc
        apply hh0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
      exact hboth.2 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    have hsum : g.natDegree + h.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, quadPoly_natDegree]
    have hg_eq1 : g.natDegree = 1 := by omega
    let q : ℚ := -(g.coeff 0) / g.coeff 1
    have hc1 : g.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0
      rwa [Polynomial.leadingCoeff, hg_eq1] at this
    have hg_deg1 : g.degree ≤ 1 := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      have hm_gt : g.natDegree < m := by
        have : (1 : WithBot ℕ) < (m : WithBot ℕ) := hm
        have hm1 : 1 < m := WithBot.coe_lt_coe.mp this
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt
    have hg_eval : g.eval q = 0 := by
      rw [Polynomial.eq_X_add_C_of_degree_le_one hg_deg1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, q]
      field_simp [hc1]
      ring
    have hq2 : q ^ 2 = (d : ℚ) := by
      have h0 : (quadPoly d).eval q = 0 := by rw [hgh, Polynomial.eval_mul, hg_eval, zero_mul]
      simp only [quadPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      linarith
    have hnum_den : (q.num : ℤ) ^ 2 = d * (q.den : ℤ) ^ 2 := by
      have hcast : ((q.num : ℤ) ^ 2 : ℚ) = ((d * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
        rw [hqeq, div_pow] at hq2
        field_simp [hden0] at hq2
        linarith
      exact_mod_cast hcast
    have hden_dvd : q.den ∣ q.num.natAbs ^ 2 := by
      have h1 : ((q.den : ℕ) : ℤ) ∣ (q.num : ℤ) ^ 2 := ⟨d * (q.den : ℤ), by linarith⟩
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_pow] using h2
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hden_dvd))
    rw [hden1] at hnum_den
    have hd_sq_eq : q.num * q.num = d := by
      have : q.num ^ 2 = d := by simpa using hnum_den
      linarith [sq q.num]
    have hu : IsUnit q.num := hd q.num ⟨1, by linarith⟩
    have hna : q.num.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    have hna2 : q.num ^ 2 = 1 := by
      have : (q.num ^ 2).natAbs = 1 := by simp [Int.natAbs_pow, hna]
      have hpos : 0 ≤ q.num ^ 2 := sq_nonneg _
      omega
    nlinarith [sq q.num]

section FixedD

variable {d : ℤ} [hf : Fact (Irreducible (quadPoly d))]

abbrev QuadK (d : ℤ) := AdjoinRoot (quadPoly d)
abbrev QuadO (d : ℤ) [Fact (Irreducible (quadPoly d))] :=
  NumberField.RingOfIntegers (AdjoinRoot (quadPoly d))

lemma finrank_quadK : Module.finrank ℚ (QuadK d) = 2 := by
  have hne : quadPoly d ≠ 0 := (quadPoly_monic d).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  rw [pb.finrank]
  dsimp only [pb]
  rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

lemma finrank_quadO : Module.finrank ℤ (QuadO d) = 2 := by
  rw [NumberField.RingOfIntegers.rank, finrank_quadK]

noncomputable def rootO (d : ℤ) [Fact (Irreducible (quadPoly d))] : QuadO d :=
  ⟨AdjoinRoot.root (quadPoly d), by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by decide), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have h := AdjoinRoot.eval₂_root (quadPoly d)
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    simpa using h⟩

lemma rootO_sq : (rootO d) ^ 2 = (d : QuadO d) := by
  ext
  change (AdjoinRoot.root (quadPoly d)) ^ 2 = (d : QuadK d)
  have h := AdjoinRoot.eval₂_root (quadPoly d)
  simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  have : (d : QuadK d) = AdjoinRoot.of (quadPoly d) (d : ℚ) := by simp
  rw [this]
  exact sub_eq_zero.mp h

noncomputable def embPos (hd : 0 ≤ d) : QuadK d →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt (d : ℝ)) (by
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [Real.sq_sqrt (by exact_mod_cast hd)]
    simp)

noncomputable def embNeg (hd : 0 ≤ d) : QuadK d →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (-Real.sqrt (d : ℝ)) (by
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [neg_sq, Real.sq_sqrt (by exact_mod_cast hd)]
    simp)

lemma embPos_root (hd : 0 ≤ d) : embPos hd (AdjoinRoot.root (quadPoly d)) = Real.sqrt (d : ℝ) :=
  AdjoinRoot.lift_root _

lemma embNeg_root (hd : 0 ≤ d) : embNeg hd (AdjoinRoot.root (quadPoly d)) = -Real.sqrt (d : ℝ) :=
  AdjoinRoot.lift_root _

lemma embPos_rat (hd : 0 ≤ d) (q : ℚ) : embPos hd (algebraMap ℚ (QuadK d) q) = (q : ℝ) := by
  change AdjoinRoot.lift (algebraMap ℚ ℝ) _ _ (AdjoinRoot.of (quadPoly d) q) = (q : ℝ)
  simp

lemma embNeg_rat (hd : 0 ≤ d) (q : ℚ) : embNeg hd (algebraMap ℚ (QuadK d) q) = (q : ℝ) := by
  change AdjoinRoot.lift (algebraMap ℚ ℝ) _ _ (AdjoinRoot.of (quadPoly d) q) = (q : ℝ)
  simp

noncomputable def conjRingHom : QuadK d →+* QuadK d :=
  AdjoinRoot.lift (algebraMap ℚ (QuadK d)) (-AdjoinRoot.root (quadPoly d)) (by
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [neg_sq]
    have h := AdjoinRoot.eval₂_root (quadPoly d)
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    simpa using h)

lemma conjRingHom_root :
    conjRingHom (d := d) (AdjoinRoot.root (quadPoly d)) = -AdjoinRoot.root (quadPoly d) :=
  AdjoinRoot.lift_root _

lemma conjRingHom_rat (q : ℚ) :
    conjRingHom (d := d) (algebraMap ℚ (QuadK d) q) = algebraMap ℚ (QuadK d) q := by
  change AdjoinRoot.lift (algebraMap ℚ (QuadK d)) _ _ (AdjoinRoot.of (quadPoly d) q) = _
  simp

lemma conjRingHom_invol (x : QuadK d) : conjRingHom (conjRingHom x) = x := by
  have hcomp : (conjRingHom (d := d)).comp (conjRingHom (d := d)) = RingHom.id (QuadK d) := by
    apply AdjoinRoot.ringHom_ext
    · ext q; simp
    · simp [conjRingHom_root]
  exact RingHom.congr_fun hcomp x

noncomputable def conjIntAlgHom : QuadK d →ₐ[ℤ] QuadK d :=
  (conjRingHom (d := d)).toIntAlgHom

noncomputable def conjO : QuadO d ≃+* QuadO d where
  toFun α := ⟨conjRingHom (α : QuadK d), α.2.map (conjIntAlgHom (d := d))⟩
  invFun α := ⟨conjRingHom (α : QuadK d), α.2.map (conjIntAlgHom (d := d))⟩
  left_inv α := by ext; exact conjRingHom_invol (α : QuadK d)
  right_inv α := by ext; exact conjRingHom_invol (α : QuadK d)
  map_mul' α β := by ext; exact map_mul (conjRingHom (d := d)) (α : QuadK d) (β : QuadK d)
  map_add' α β := by ext; exact map_add (conjRingHom (d := d)) (α : QuadK d) (β : QuadK d)

lemma conjO_rootO : conjO (d := d) (rootO d) = -rootO d := by
  ext
  exact conjRingHom_root

lemma embPos_conj (hd : 0 ≤ d) (x : QuadK d) : embPos hd (conjRingHom x) = embNeg hd x := by
  have h1 : (embPos hd).comp (conjRingHom (d := d)) = embNeg hd := by
    apply AdjoinRoot.ringHom_ext
    · ext q; simp
    · simp [conjRingHom_root, embPos_root, embNeg_root]
  exact RingHom.congr_fun h1 x

lemma embNeg_conj (hd : 0 ≤ d) (x : QuadK d) : embNeg hd (conjRingHom x) = embPos hd x := by
  have := embPos_conj hd (conjRingHom x)
  rw [conjRingHom_invol] at this
  exact this.symm

lemma quadK_decomp (x : QuadK d) :
    ∃ r s : ℚ, x = algebraMap ℚ (QuadK d) r + algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d) := by
  have hne : quadPoly d ≠ 0 := (quadPoly_monic d).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = 2 := by dsimp only [pb]; rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
  let b : Module.Basis (Fin 2) ℚ (QuadK d) := pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by simp [b, pb]
  have hb1 : b 1 = AdjoinRoot.root (quadPoly d) := by
    simp [b, pb, AdjoinRoot.powerBasis_gen]
  refine ⟨b.repr x 0, b.repr x 1, ?_⟩
  have hsum := b.sum_repr x
  rw [Fin.sum_univ_two, hb0, hb1] at hsum
  simpa [Algebra.smul_def, mul_one] using hsum.symm

lemma algebra_norm_quadK (r s : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (QuadK d) r +
      algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)) = r ^ 2 - (d : ℚ) * s ^ 2 := by
  have hne : quadPoly d ≠ 0 := (quadPoly_monic d).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = 2 := by dsimp only [pb]; rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
  let b : Module.Basis (Fin 2) ℚ (QuadK d) := pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by simp [b, pb]
  have hb1 : b 1 = AdjoinRoot.root (quadPoly d) := by
    simp [b, pb, AdjoinRoot.powerBasis_gen]
  have hroot2 : (AdjoinRoot.root (quadPoly d)) ^ 2 = algebraMap ℚ (QuadK d) (d : ℚ) := by
    have h := AdjoinRoot.eval₂_root (quadPoly d)
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  set x : QuadK d := algebraMap ℚ (QuadK d) r + algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)
  have hmx0 : x * b 0 = r • b 0 + s • b 1 := by
    simp only [hb0, hb1, mul_one, Algebra.smul_def, x]
  have hmx1 : x * b 1 = (s * (d : ℚ)) • b 0 + r • b 1 := by
    simp only [hb0, hb1, Algebra.smul_def, mul_one, x]
    calc (algebraMap ℚ (QuadK d) r + algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)) *
          AdjoinRoot.root (quadPoly d)
        = algebraMap ℚ (QuadK d) s * (AdjoinRoot.root (quadPoly d)) ^ 2 +
          algebraMap ℚ (QuadK d) r * AdjoinRoot.root (quadPoly d) := by ring
      _ = algebraMap ℚ (QuadK d) (s * (d : ℚ)) +
          algebraMap ℚ (QuadK d) r * AdjoinRoot.root (quadPoly d) := by
          rw [hroot2, map_mul]
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix b x 0 0 = r := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx0, map_add, map_smul, map_smul]; simp
  have h10 : Algebra.leftMulMatrix b x 1 0 = s := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx0, map_add, map_smul, map_smul]; simp
  have h01 : Algebra.leftMulMatrix b x 0 1 = s * (d : ℚ) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx1, map_add, map_smul, map_smul]; simp
  have h11 : Algebra.leftMulMatrix b x 1 1 = r := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx1, map_add, map_smul, map_smul]; simp
  rw [h00, h10, h01, h11]
  ring

lemma algebra_trace_quadK (r s : ℚ) :
    Algebra.trace ℚ (QuadK d) (algebraMap ℚ (QuadK d) r +
      algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)) = 2 * r := by
  have hne : quadPoly d ≠ 0 := (quadPoly_monic d).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = 2 := by dsimp only [pb]; rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
  let b : Module.Basis (Fin 2) ℚ (QuadK d) := pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by simp [b, pb]
  have hb1 : b 1 = AdjoinRoot.root (quadPoly d) := by
    simp [b, pb, AdjoinRoot.powerBasis_gen]
  have hroot2 : (AdjoinRoot.root (quadPoly d)) ^ 2 = algebraMap ℚ (QuadK d) (d : ℚ) := by
    have h := AdjoinRoot.eval₂_root (quadPoly d)
    simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  set x : QuadK d := algebraMap ℚ (QuadK d) r + algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)
  have hmx0 : x * b 0 = r • b 0 + s • b 1 := by
    simp only [hb0, hb1, mul_one, Algebra.smul_def, x]
  have hmx1 : x * b 1 = (s * (d : ℚ)) • b 0 + r • b 1 := by
    simp only [hb0, hb1, Algebra.smul_def, mul_one, x]
    calc (algebraMap ℚ (QuadK d) r + algebraMap ℚ (QuadK d) s * AdjoinRoot.root (quadPoly d)) *
          AdjoinRoot.root (quadPoly d)
        = algebraMap ℚ (QuadK d) s * (AdjoinRoot.root (quadPoly d)) ^ 2 +
          algebraMap ℚ (QuadK d) r * AdjoinRoot.root (quadPoly d) := by ring
      _ = algebraMap ℚ (QuadK d) (s * (d : ℚ)) +
          algebraMap ℚ (QuadK d) r * AdjoinRoot.root (quadPoly d) := by
          rw [hroot2, map_mul]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
  have h00 : Algebra.leftMulMatrix b x 0 0 = r := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx0, map_add, map_smul, map_smul]; simp
  have h11 : Algebra.leftMulMatrix b x 1 1 = r := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmx1, map_add, map_smul, map_smul]; simp
  rw [h00, h11]
  ring

lemma norm_int_eq_emb_mul (hd : 0 ≤ d) (α : QuadO d) :
    ((Algebra.norm ℤ α : ℤ) : ℝ) = embPos hd (α : QuadK d) * embNeg hd (α : QuadK d) := by
  have hloc : Algebra.norm ℚ (α : QuadK d) = ((Algebra.norm ℤ α : ℤ) : ℚ) := by
    change Algebra.norm ℚ (algebraMap (QuadO d) (QuadK d) α) =
      algebraMap ℤ ℚ (Algebra.norm ℤ α)
    exact Algebra.norm_localization ℤ (nonZeroDivisors ℤ) α
  obtain ⟨r, s, hx⟩ := quadK_decomp (d := d) (α : QuadK d)
  have hq : ((Algebra.norm ℤ α : ℤ) : ℚ) = r ^ 2 - (d : ℚ) * s ^ 2 := by
    rw [← hloc, hx, algebra_norm_quadK]
  have hr : ((Algebra.norm ℤ α : ℤ) : ℝ) = (r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2 := by
    have := congrArg (Rat.cast (K := ℝ)) hq
    simpa using this
  rw [hr, hx, map_add, map_mul, map_add, map_mul, embPos_rat, embPos_rat, embPos_root,
    embNeg_rat, embNeg_rat, embNeg_root]
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd)
  nlinarith

lemma absNorm_span_eq_abs_emb_mul (hd : 0 ≤ d) (α : QuadO d) :
    (Ideal.absNorm (Ideal.span ({α} : Set (QuadO d))) : ℝ) =
      |embPos hd (α : QuadK d) * embNeg hd (α : QuadK d)| := by
  rw [Ideal.absNorm_span_singleton, ← norm_int_eq_emb_mul hd α]
  have h1 : (((Algebra.norm ℤ α).natAbs : ℤ) : ℝ) = |((Algebra.norm ℤ α : ℤ) : ℝ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  rw [Int.cast_natCast] at h1
  exact h1

lemma emb_sub_eq_int_mul_sqrt (hd_sq : Squarefree d) (hd : 0 < d) (α : QuadO d) :
    ∃ y : ℤ, embPos hd.le (α : QuadK d) - embNeg hd.le (α : QuadK d) = (y : ℝ) * Real.sqrt (d : ℝ) := by
  obtain ⟨r, s, hx⟩ := quadK_decomp (d := d) (α : QuadK d)
  have htr : Algebra.trace ℚ (QuadK d) (α : QuadK d) = ((Algebra.trace ℤ (QuadO d) α : ℤ) : ℚ) := by
    change Algebra.trace ℚ (QuadK d) (algebraMap (QuadO d) (QuadK d) α) =
      algebraMap ℤ ℚ (Algebra.trace ℤ (QuadO d) α)
    exact Algebra.trace_localization ℤ (nonZeroDivisors ℤ) α
  have hnm : Algebra.norm ℚ (α : QuadK d) = ((Algebra.norm ℤ α : ℤ) : ℚ) := by
    change Algebra.norm ℚ (algebraMap (QuadO d) (QuadK d) α) =
      algebraMap ℤ ℚ (Algebra.norm ℤ α)
    exact Algebra.norm_localization ℤ (nonZeroDivisors ℤ) α
  have hr2 : 2 * r = ((Algebra.trace ℤ (QuadO d) α : ℤ) : ℚ) := by
    rw [← htr, hx, algebra_trace_quadK]
  have hnorm : r ^ 2 - (d : ℚ) * s ^ 2 = ((Algebra.norm ℤ α : ℤ) : ℚ) := by
    rw [← hnm, hx, algebra_norm_quadK]
  set t : ℚ := 2 * s
  have hdt2 : (d : ℚ) * t ^ 2 =
      (((Algebra.trace ℤ (QuadO d) α : ℤ) ^ 2 - 4 * Algebra.norm ℤ α : ℤ) : ℚ) := by
    push_cast
    dsimp only [t]
    rw [← hr2, ← hnorm]
    ring
  set m : ℤ := (Algebra.trace ℤ (QuadO d) α) ^ 2 - 4 * Algebra.norm ℤ α
  have hm : d * (t.num : ℤ) ^ 2 = m * (t.den : ℤ) ^ 2 := by
    have hcast : ((d * (t.num : ℤ) ^ 2 : ℤ) : ℚ) = ((m * (t.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      have ht : t = (t.num : ℚ) / (t.den : ℚ) := t.num_div_den.symm
      have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
      rw [ht, div_pow] at hdt2
      field_simp [hden0] at hdt2
      linarith
    exact_mod_cast hcast
  have hden2_dvd : t.den ^ 2 ∣ d.natAbs * t.num.natAbs ^ 2 := by
    have h1 : ((t.den ^ 2 : ℕ) : ℤ) ∣ d * (t.num : ℤ) ^ 2 := ⟨m, by push_cast; linarith⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
  have hcop : Nat.Coprime (t.den ^ 2) (t.num.natAbs ^ 2) := (t.reduced.symm).pow 2 2
  have hden2_dvd_d : t.den ^ 2 ∣ d.natAbs := hcop.dvd_of_dvd_mul_right hden2_dvd
  have hden_dvd_Z : ((t.den : ℤ) * (t.den : ℤ)) ∣ d := by
    have h1 : ((t.den ^ 2 : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hden2_dvd_d
    have h2 : (d.natAbs : ℤ) ∣ d := Int.natAbs_dvd_self
    have h3 := h1.trans h2
    simpa [sq] using h3
  have hu : IsUnit (t.den : ℤ) := hd_sq (t.den : ℤ) hden_dvd_Z
  have hden1 : t.den = 1 := by
    have := Int.isUnit_iff_natAbs_eq.mp hu
    simpa using this
  refine ⟨t.num, ?_⟩
  have ht_eq : (t : ℝ) = (t.num : ℝ) := by
    have : t = (t.num : ℚ) := by rw [← t.num_div_den, hden1]; simp
    exact_mod_cast this
  rw [hx, map_add, map_mul, map_add, map_mul, embPos_rat, embPos_rat, embPos_root,
    embNeg_rat, embNeg_rat, embNeg_root]
  have h2s : 2 * (s : ℝ) = (t.num : ℝ) := by
    rw [← ht_eq]
    dsimp only [t]
    push_cast
    rfl
  calc (r : ℝ) + (s : ℝ) * Real.sqrt (d : ℝ) - ((r : ℝ) + (s : ℝ) * -Real.sqrt (d : ℝ))
      = (2 * (s : ℝ)) * Real.sqrt (d : ℝ) := by ring
    _ = (t.num : ℝ) * Real.sqrt (d : ℝ) := by rw [h2s]

lemma conjO_eq_self_of_emb_eq (hd : 0 < d) {α : QuadO d}
    (heq : embPos hd.le (α : QuadK d) = embNeg hd.le (α : QuadK d)) :
    conjO α = α := by
  obtain ⟨r, s, hx⟩ := quadK_decomp (d := d) (α : QuadK d)
  rw [hx, map_add, map_mul, map_add, map_mul, embPos_rat, embPos_rat, embPos_root,
    embNeg_rat, embNeg_rat, embNeg_root] at heq
  have hsq : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hs0 : (s : ℝ) = 0 := by nlinarith
  have hs0q : s = 0 := by exact_mod_cast hs0
  ext
  change conjRingHom (α : QuadK d) = (α : QuadK d)
  rw [hx, hs0q, map_zero, zero_mul, add_zero]
  exact conjRingHom_rat r

lemma absNorm_map_conjO (J : Ideal (QuadO d)) :
    Ideal.absNorm (J.map (conjO (d := d)).toRingHom) = Ideal.absNorm J := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  have heq : (QuadO d ⧸ J) ≃+* (QuadO d ⧸ J.map (conjO (d := d)).toRingHom) :=
    Ideal.quotientEquiv J (J.map (conjO (d := d)).toRingHom) (conjO (d := d)) rfl
  exact (Nat.card_congr heq.toEquiv).symm

lemma embPos_coe_int (hd : 0 ≤ d) (a : ℤ) :
    embPos hd (((a : QuadO d) : QuadK d)) = (a : ℝ) := by
  change embPos hd ((a : QuadK d)) = (a : ℝ)
  exact map_intCast (embPos hd) a

lemma embNeg_coe_int (hd : 0 ≤ d) (a : ℤ) :
    embNeg hd (((a : QuadO d) : QuadK d)) = (a : ℝ) := by
  change embNeg hd ((a : QuadK d)) = (a : ℝ)
  exact map_intCast (embNeg hd) a

lemma pigeonhole_minkowski_ge_zero (hd : 1 < d) (J : Ideal (QuadO d)) (hJ : J ≠ ⊥)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ γ ∈ J, γ ≠ 0 ∧
      |embPos (by omega) (γ : QuadK d)| ≤
        8 * Real.sqrt (J.absNorm : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T ∧
      |embNeg (by omega) (γ : QuadK d)| ≤
        Real.sqrt (J.absNorm : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T) := by
  have hd0 : 0 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  set N : ℕ := J.absNorm
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have : Finite (QuadO d ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp (by omega)
  let _ : Fintype (QuadO d ⧸ J) := Fintype.ofFinite _
  have hcardQ : Fintype.card (QuadO d ⧸ J) = N := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  set sqd : ℝ := Real.sqrt (d : ℝ)
  have hsqd_pos : 0 < sqd := Real.sqrt_pos.mpr hd_pos
  have hsqd_gt1 : 1 < sqd := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set U₀ : ℝ := Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T
  set V₀ : ℝ := Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T)
  have hU₀_pos : 0 < U₀ := by positivity
  have hV₀_pos : 0 < V₀ := by positivity
  have hV₀_le_U₀ : V₀ ≤ U₀ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  have hUV : U₀ * V₀ = (N : ℝ) * sqd := by
    have hexp : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_Rpos.le
    have hd14 : (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = sqd := by
      rw [← Real.rpow_add hd_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc U₀ * V₀ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp T * Real.exp (-T)) := by ring
      _ = (N : ℝ) * sqd * 1 := by rw [hsqN, hd14, hexp]
      _ = (N : ℝ) * sqd := mul_one _
  have hU₀_ge1 : 1 ≤ U₀ := by
    have h1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN_pos)
    have h2 : 1 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : 1 ≤ Real.exp T := Real.one_le_exp hT
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  let mkO : ℤ → ℤ → QuadO d := fun a b => (a : QuadO d) + (b : QuadO d) * rootO d
  have hmk_pos : ∀ a b : ℤ, embPos hd0 ((mkO a b : QuadO d) : QuadK d) = (a : ℝ) + (b : ℝ) * sqd := by
    intro a b
    dsimp only [mkO]
    change embPos hd0 (algebraMap (QuadO d) (QuadK d) ((a : QuadO d) + (b : QuadO d) * rootO d)) = _
    rw [map_add, map_mul, map_add, map_mul, map_intCast, map_intCast, map_intCast, map_intCast]
    change (a : ℝ) + (b : ℝ) * embPos hd0 (AdjoinRoot.root (quadPoly d)) = _
    rw [embPos_root]
  have hmk_neg : ∀ a b : ℤ, embNeg hd0 ((mkO a b : QuadO d) : QuadK d) = (a : ℝ) - (b : ℝ) * sqd := by
    intro a b
    dsimp only [mkO]
    change embNeg hd0 (algebraMap (QuadO d) (QuadK d) ((a : QuadO d) + (b : QuadO d) * rootO d)) = _
    rw [map_add, map_mul, map_add, map_mul, map_intCast, map_intCast, map_intCast, map_intCast]
    change (a : ℝ) + (b : ℝ) * embNeg hd0 (AdjoinRoot.root (quadPoly d)) = _
    rw [embNeg_root]
    ring
  have hmk_sub : ∀ a₁ b₁ a₂ b₂ : ℤ, mkO (a₂ - a₁) (b₂ - b₁) = mkO a₂ b₂ - mkO a₁ b₁ := by
    intro a₁ b₁ a₂ b₂
    dsimp only [mkO]
    push_cast
    ring
  have hmk_ne : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → mkO a b ≠ 0 := by
    intro a b hab h0
    have hp0 : embPos hd0 ((mkO a b : QuadO d) : QuadK d) = 0 := by rw [h0]; simp
    have hn0 : embNeg hd0 ((mkO a b : QuadO d) : QuadK d) = 0 := by rw [h0]; simp
    rw [hmk_pos] at hp0
    rw [hmk_neg] at hn0
    have ha0 : (a : ℝ) = 0 := by linarith
    have hb0 : (b : ℝ) = 0 := by nlinarith
    have haZ : a = 0 := by exact_mod_cast ha0
    have hbZ : b = 0 := by exact_mod_cast hb0
    rcases hab with h | h <;> contradiction
  by_cases hV1 : V₀ ≤ 1
  · -- Case 1: V0 <= 1
    let L : ℕ := Nat.ceil (1 / V₀)
    have hL_ge : 1 / V₀ ≤ (L : ℝ) := Nat.le_ceil (1 / V₀)
    have hL_pos : 0 < L := by
      have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (div_pos one_pos hV₀_pos) hL_ge
      exact_mod_cast this
    have hL_le : (L : ℝ) ≤ 2 / V₀ := by
      have hlt : (L : ℝ) < 1 / V₀ + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_one hV₀_pos.le)
      have h1 : (1 : ℝ) ≤ 1 / V₀ := (one_le_div hV₀_pos).mpr hV1
      have h2 : 1 / V₀ + 1 / V₀ = 2 / V₀ := by ring
      linarith
    let aFun : ℕ → ℤ := fun b => Int.floor ((b : ℝ) * sqd)
    let xFun : ℕ → ℝ := fun b => (b : ℝ) * sqd - (aFun b : ℝ)
    have hx_bounds : ∀ b : ℕ, 0 ≤ xFun b ∧ xFun b < 1 := fun b =>
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    let φ : Fin (N * L + 1) → (QuadO d ⧸ J) × Fin L := fun b =>
      (Ideal.Quotient.mk J (mkO (aFun b.1) (b.1 : ℤ)),
        ⟨Nat.floor ((L : ℝ) * xFun b.1), by
          rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg L) (hx_bounds b.1).1)]
          have hL_Rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
          nlinarith [(hx_bounds b.1).2]⟩)
    have hcard_lt : Fintype.card ((QuadO d ⧸ J) × Fin L) < Fintype.card (Fin (N * L + 1)) := by
      rw [Fintype.card_prod, hcardQ, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    have hord : b₁.1 < b₂.1 ∨ b₂.1 < b₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    obtain ⟨c₁, c₂, hclt, hceq⟩ : ∃ c₁ c₂ : Fin (N * L + 1), c₁.1 < c₂.1 ∧ φ c₁ = φ c₂ := by
      rcases hord with h | h
      · exact ⟨b₁, b₂, h, hfeq⟩
      · exact ⟨b₂, b₁, h, hfeq.symm⟩
    set γ : QuadO d := mkO (aFun c₂.1 - aFun c₁.1) ((c₂.1 : ℤ) - (c₁.1 : ℤ))
    have hγJ : γ ∈ J := by
      dsimp only [γ]
      rw [hmk_sub]
      have hq : Ideal.Quotient.mk J (mkO (aFun c₁.1) (c₁.1 : ℤ)) =
          Ideal.Quotient.mk J (mkO (aFun c₂.1) (c₂.1 : ℤ)) := congrArg Prod.fst hceq
      exact Ideal.Quotient.eq.mp hq.symm
    have hγne : γ ≠ 0 := hmk_ne _ _ (Or.inr (by omega))
    have hfl_eq : Nat.floor ((L : ℝ) * xFun c₁.1) = Nat.floor ((L : ℝ) * xFun c₂.1) :=
      congrArg (fun p => p.2.1) hceq
    have hneg_bd : |embNeg hd0 (γ : QuadK d)| ≤ V₀ := by
      rw [hmk_neg]
      have hrew : ((aFun c₂.1 - aFun c₁.1 : ℤ) : ℝ) - (((c₂.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℝ) * sqd =
          xFun c₁.1 - xFun c₂.1 := by
        dsimp only [xFun]
        push_cast
        ring
      rw [hrew]
      have hL_Rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have h1a : (Nat.floor ((L : ℝ) * xFun c₁.1) : ℝ) ≤ (L : ℝ) * xFun c₁.1 :=
        Nat.floor_le (mul_nonneg hL_Rpos.le (hx_bounds c₁.1).1)
      have h1b : (L : ℝ) * xFun c₁.1 < (Nat.floor ((L : ℝ) * xFun c₁.1) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2a : (Nat.floor ((L : ℝ) * xFun c₂.1) : ℝ) ≤ (L : ℝ) * xFun c₂.1 :=
        Nat.floor_le (mul_nonneg hL_Rpos.le (hx_bounds c₂.1).1)
      have h2b : (L : ℝ) * xFun c₂.1 < (Nat.floor ((L : ℝ) * xFun c₂.1) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hflR : (Nat.floor ((L : ℝ) * xFun c₁.1) : ℝ) = (Nat.floor ((L : ℝ) * xFun c₂.1) : ℝ) := by
        exact_mod_cast hfl_eq
      have hLdiff : |(L : ℝ) * (xFun c₁.1 - xFun c₂.1)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith only [h1a, h1b, h2a, h2b, hflR]
      rw [abs_mul, abs_of_pos hL_Rpos] at hLdiff
      have hdiv : |xFun c₁.1 - xFun c₂.1| < 1 / (L : ℝ) := by
        rw [lt_div_iff₀ hL_Rpos]
        linarith only [hLdiff]
      have hinv : 1 / (L : ℝ) ≤ V₀ := by
        rw [div_le_iff₀ hL_Rpos]
        have := (div_le_iff₀ hV₀_pos).mp hL_ge
        linarith only [this]
      linarith only [hdiv, hinv]
    have hpos_bd : |embPos hd0 (γ : QuadK d)| ≤ 8 * U₀ := by
      rw [hmk_pos]
      have hrew : ((aFun c₂.1 - aFun c₁.1 : ℤ) : ℝ) + (((c₂.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℝ) * sqd =
          2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd - (xFun c₂.1 - xFun c₁.1) := by
        dsimp only [xFun]
        push_cast
        ring
      rw [hrew]
      have hcdiff : (c₂.1 : ℝ) - (c₁.1 : ℝ) ≤ (N : ℝ) * (L : ℝ) := by
        have : c₂.1 ≤ N * L := by omega
        have h2 : (c₂.1 : ℝ) ≤ (N : ℝ) * (L : ℝ) := by exact_mod_cast this
        have h1 : (0 : ℝ) ≤ (c₁.1 : ℝ) := Nat.cast_nonneg _
        linarith only [h1, h2]
      have hcdiff0 : 0 ≤ (c₂.1 : ℝ) - (c₁.1 : ℝ) := by
        have : (c₁.1 : ℝ) ≤ (c₂.1 : ℝ) := by exact_mod_cast hclt.le
        linarith only [this]
      have hx_diff : |xFun c₂.1 - xFun c₁.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [(hx_bounds c₁.1).1, (hx_bounds c₁.1).2, (hx_bounds c₂.1).1, (hx_bounds c₂.1).2]
      have htri : |2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd - (xFun c₂.1 - xFun c₁.1)| ≤
          2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd + 1 := by
        have hnn : 0 ≤ 2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd := by positivity
        rw [sub_eq_add_neg]
        have h1 := abs_add_le (2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd) (-(xFun c₂.1 - xFun c₁.1))
        rw [abs_of_nonneg hnn, abs_neg] at h1
        linarith only [h1, hx_diff]
      have hNL : 2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd ≤ 4 * U₀ := by
        have h1 : 2 * ((c₂.1 : ℝ) - (c₁.1 : ℝ)) * sqd ≤ 2 * ((N : ℝ) * (L : ℝ)) * sqd := by
          have : 0 ≤ 2 * sqd := by positivity
          nlinarith only [hcdiff, this]
        have h2 : 2 * ((N : ℝ) * (L : ℝ)) * sqd ≤ 2 * ((N : ℝ) * (2 / V₀)) * sqd := by
          have : 0 ≤ 2 * (N : ℝ) * sqd := by positivity
          nlinarith only [hL_le, this]
        have h3 : 2 * ((N : ℝ) * (2 / V₀)) * sqd = 4 * U₀ := by
          have hUeq : (N : ℝ) * sqd / V₀ = U₀ := by
            rw [div_eq_iff hV₀_pos.ne', hUV]
          calc 2 * ((N : ℝ) * (2 / V₀)) * sqd = 4 * ((N : ℝ) * sqd / V₀) := by ring
            _ = 4 * U₀ := by rw [hUeq]
        linarith only [h1, h2, h3]
      linarith only [htri, hNL, hU₀_ge1]
    exact ⟨γ, hγJ, hγne, by linarith only [hpos_bd], hneg_bd⟩
  · push Not at hV1
    by_cases hNV : (N : ℝ) < V₀
    · -- Case 2: 1 < V0 and N < V0
      let φ : Fin (N + 1) → (QuadO d ⧸ J) := fun a => Ideal.Quotient.mk J (mkO (a.1 : ℤ) 0)
      have hcard_lt : Fintype.card (QuadO d ⧸ J) < Fintype.card (Fin (N + 1)) := by
        rw [hcardQ, Fintype.card_fin]; omega
      obtain ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
      obtain ⟨c₁, c₂, hclt, hceq⟩ : ∃ c₁ c₂ : Fin (N + 1), c₁.1 < c₂.1 ∧ φ c₁ = φ c₂ := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact ⟨a₁, a₂, h, hfeq⟩
        · exact ⟨a₂, a₁, h, hfeq.symm⟩
      set γ : QuadO d := mkO ((c₂.1 : ℤ) - (c₁.1 : ℤ)) (0 - 0)
      have hγJ : γ ∈ J := by
        dsimp only [γ]
        rw [hmk_sub]
        exact Ideal.Quotient.eq.mp hceq.symm
      have hγne : γ ≠ 0 := hmk_ne _ _ (Or.inl (by omega))
      have hdiff_le : |(c₂.1 : ℝ) - (c₁.1 : ℝ)| ≤ (N : ℝ) := by
        have h2 : (c₂.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : c₂.1 ≤ N)
        have h1 : (0 : ℝ) ≤ (c₁.1 : ℝ) := Nat.cast_nonneg _
        have hlt : (c₁.1 : ℝ) ≤ (c₂.1 : ℝ) := by exact_mod_cast hclt.le
        rw [abs_of_nonneg (by linarith only [hlt])]
        linarith only [h1, h2]
      refine ⟨γ, hγJ, hγne, ?_, ?_⟩
      · rw [hmk_pos]
        simp only [sub_self, Int.cast_zero, zero_mul, add_zero, Int.cast_sub, Int.cast_natCast]
        linarith only [hdiff_le, hNV, hV₀_le_U₀, hU₀_pos]
      · rw [hmk_neg]
        simp only [sub_self, Int.cast_zero, zero_mul, sub_zero, Int.cast_sub, Int.cast_natCast]
        linarith only [hdiff_le, hNV]
    · -- Case 3: 1 < V0 and V0 <= N
      push Not at hNV
      have hU₀_ge_sqd : sqd ≤ U₀ := by
        have h1 : sqd * V₀ ≤ (N : ℝ) * sqd := by nlinarith only [hNV, hsqd_pos]
        rw [← hUV] at h1
        nlinarith only [h1, hV₀_pos]
      let K : ℕ := Nat.ceil (2 * U₀ / sqd)
      let R : ℕ := Nat.floor V₀
      have hK_ge : 2 * U₀ / sqd ≤ (K : ℝ) := Nat.le_ceil _
      have hK_lt : (K : ℝ) < 2 * U₀ / sqd + 1 := Nat.ceil_lt_add_one (by positivity)
      have hR_le : (R : ℝ) ≤ V₀ := Nat.floor_le hV₀_pos.le
      have hR_pos : 1 ≤ R := Nat.le_floor (by push_cast; linarith only [hV1])
      have hR_half : V₀ / 2 < (R : ℝ) := by
        by_cases hV2 : V₀ < 2
        · have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
          linarith only [hV2, this]
        · have := Nat.lt_floor_add_one V₀
          linarith only [hV2, this]
      have hNR : N < (K + 1) * R := by
        have hR : (N : ℝ) < (((K + 1) * R : ℕ) : ℝ) := by
          push_cast
          have h1 : (2 * U₀ / sqd) * (V₀ / 2) = (N : ℝ) := by
            rw [show 2 * U₀ / sqd * (V₀ / 2) = U₀ * V₀ / sqd by ring, hUV,
              mul_div_cancel_right₀ _ hsqd_pos.ne']
          have hK1 : 2 * U₀ / sqd < (K : ℝ) + 1 := by linarith only [hK_ge]
          have hprod := mul_lt_mul_of_pos_right hK1 (div_pos hV₀_pos (by norm_num : (0 : ℝ) < 2))
          have hprod2 := mul_lt_mul_of_pos_left hR_half (show (0 : ℝ) < (K : ℝ) + 1 by positivity)
          linarith only [h1, hprod, hprod2]
        exact_mod_cast hR
      let aFun : ℕ → ℕ → ℤ := fun b r => Int.floor ((b : ℝ) * sqd) + (r : ℤ)
      let xFun : ℕ → ℝ := fun b => (b : ℝ) * sqd - (Int.floor ((b : ℝ) * sqd) : ℝ)
      have hx_bounds : ∀ b : ℕ, 0 ≤ xFun b ∧ xFun b < 1 := fun b =>
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      let φ : Fin (K + 1) × Fin R → (QuadO d ⧸ J) := fun p =>
        Ideal.Quotient.mk J (mkO (aFun p.1.1 p.2.1) (p.1.1 : ℤ))
      have hcard_lt : Fintype.card (QuadO d ⧸ J) < Fintype.card (Fin (K + 1) × Fin R) := by
        rw [hcardQ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hNR
      obtain ⟨p₁, p₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
      set γ : QuadO d := mkO (aFun p₂.1.1 p₂.2.1 - aFun p₁.1.1 p₁.2.1) ((p₂.1.1 : ℤ) - (p₁.1.1 : ℤ))
      have hγJ : γ ∈ J := by
        dsimp only [γ]
        rw [hmk_sub]
        exact Ideal.Quotient.eq.mp hfeq.symm
      have hγne : γ ≠ 0 := by
        apply hmk_ne
        by_cases hb : p₁.1 = p₂.1
        · left
          have hr : p₁.2 ≠ p₂.2 := fun hr => hne (Prod.ext hb hr)
          have hrval : p₁.2.1 ≠ p₂.2.1 := Fin.val_ne_of_ne hr
          have hbval : p₁.1.1 = p₂.1.1 := congrArg Fin.val hb
          dsimp only [aFun]
          rw [hbval]
          omega
        · right
          have hbval : p₁.1.1 ≠ p₂.1.1 := Fin.val_ne_of_ne hb
          omega
      have hneg_bd : |embNeg hd0 (γ : QuadK d)| ≤ V₀ := by
        rw [hmk_neg]
        have hrew : ((aFun p₂.1.1 p₂.2.1 - aFun p₁.1.1 p₁.2.1 : ℤ) : ℝ) -
            (((p₂.1.1 : ℤ) - (p₁.1.1 : ℤ) : ℤ) : ℝ) * sqd =
            ((p₂.2.1 : ℝ) - xFun p₂.1.1) - ((p₁.2.1 : ℝ) - xFun p₁.1.1) := by
          dsimp only [aFun, xFun]
          push_cast
          ring
        rw [hrew]
        have hr1 : (p₁.2.1 : ℝ) ≤ (R : ℝ) - 1 := by
          have : p₁.2.1 + 1 ≤ R := p₁.2.2
          have : (p₁.2.1 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast this
          linarith only [this]
        have hr2 : (p₂.2.1 : ℝ) ≤ (R : ℝ) - 1 := by
          have : p₂.2.1 + 1 ≤ R := p₂.2.2
          have : (p₂.2.1 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast this
          linarith only [this]
        have h01 : (0 : ℝ) ≤ (p₁.2.1 : ℝ) := Nat.cast_nonneg _
        have h02 : (0 : ℝ) ≤ (p₂.2.1 : ℝ) := Nat.cast_nonneg _
        have habs : |((p₂.2.1 : ℝ) - xFun p₂.1.1) - ((p₁.2.1 : ℝ) - xFun p₁.1.1)| ≤ (R : ℝ) := by
          rw [abs_le]
          constructor <;> linarith only [hr1, hr2, h01, h02, (hx_bounds p₁.1.1).1,
            (hx_bounds p₁.1.1).2, (hx_bounds p₂.1.1).1, (hx_bounds p₂.1.1).2]
        linarith only [habs, hR_le]
      have hpos_bd : |embPos hd0 (γ : QuadK d)| ≤ 8 * U₀ := by
        rw [hmk_pos]
        have hrew : ((aFun p₂.1.1 p₂.2.1 - aFun p₁.1.1 p₁.2.1 : ℤ) : ℝ) +
            (((p₂.1.1 : ℤ) - (p₁.1.1 : ℤ) : ℤ) : ℝ) * sqd =
            2 * ((p₂.1.1 : ℝ) - (p₁.1.1 : ℝ)) * sqd +
              (((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) - (xFun p₂.1.1 - xFun p₁.1.1)) := by
          dsimp only [aFun, xFun]
          push_cast
          ring
        rw [hrew]
        have hbdiff : |(p₂.1.1 : ℝ) - (p₁.1.1 : ℝ)| ≤ (K : ℝ) := by
          have h1 : (p₁.1.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : p₁.1.1 ≤ K)
          have h2 : (p₂.1.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : p₂.1.1 ≤ K)
          have h01 : (0 : ℝ) ≤ (p₁.1.1 : ℝ) := Nat.cast_nonneg _
          have h02 : (0 : ℝ) ≤ (p₂.1.1 : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith only [h1, h2, h01, h02]
        have hrdiff : |(p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)| ≤ (R : ℝ) := by
          have h1 : (p₁.2.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : p₁.2.1 ≤ R)
          have h2 : (p₂.2.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : p₂.2.1 ≤ R)
          have h01 : (0 : ℝ) ≤ (p₁.2.1 : ℝ) := Nat.cast_nonneg _
          have h02 : (0 : ℝ) ≤ (p₂.2.1 : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith only [h1, h2, h01, h02]
        have hxdiff : |xFun p₂.1.1 - xFun p₁.1.1| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith only [(hx_bounds p₁.1.1).1, (hx_bounds p₁.1.1).2,
            (hx_bounds p₂.1.1).1, (hx_bounds p₂.1.1).2]
        have h2K : 2 * (K : ℝ) * sqd ≤ 4 * U₀ + 2 * sqd := by
          have h1 : (K : ℝ) * sqd ≤ (2 * U₀ / sqd + 1) * sqd := by nlinarith only [hK_lt, hsqd_pos]
          have h2 : (2 * U₀ / sqd + 1) * sqd = 2 * U₀ + sqd := by
            field_simp [hsqd_pos.ne']
          linarith only [h1, h2]
        have htri1 := abs_add_le (2 * ((p₂.1.1 : ℝ) - (p₁.1.1 : ℝ)) * sqd)
          (((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) - (xFun p₂.1.1 - xFun p₁.1.1))
        have htri2 : |((p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)) - (xFun p₂.1.1 - xFun p₁.1.1)| ≤
            |(p₂.2.1 : ℝ) - (p₁.2.1 : ℝ)| + |xFun p₂.1.1 - xFun p₁.1.1| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        have hterm1 : |2 * ((p₂.1.1 : ℝ) - (p₁.1.1 : ℝ)) * sqd| ≤ 2 * (K : ℝ) * sqd := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqd_pos]
          nlinarith only [hbdiff, hsqd_pos]
        linarith only [htri1, htri2, hterm1, hrdiff, hxdiff, h2K, hR_le, hV₀_le_U₀, hU₀_ge_sqd, hU₀_ge1]
      exact ⟨γ, hγJ, hγne, by linarith only [hpos_bd], hneg_bd⟩

lemma pigeonhole_minkowski (hd : 1 < d) (J : Ideal (QuadO d)) (hJ : J ≠ ⊥) (T : ℝ) :
    ∃ γ ∈ J, γ ≠ 0 ∧
      |embPos (by omega) (γ : QuadK d) * embNeg (by omega) (γ : QuadK d)| ≤
        8 * (J.absNorm : ℝ) * Real.sqrt (d : ℝ) ∧
      |(1 / 2 : ℝ) * Real.log (|embPos (by omega) (γ : QuadK d)| /
          |embNeg (by omega) (γ : QuadK d)|) - T| ≤
        (1 / 4 : ℝ) * Real.log (d : ℝ) + Real.log 8 := by
  have hd0 : 0 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set N : ℕ := J.absNorm
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hex : ∃ γ ∈ J, γ ≠ 0 ∧
      |embPos hd0 (γ : QuadK d)| ≤ 8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T ∧
      |embNeg hd0 (γ : QuadK d)| ≤ 8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T) ∧
      |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)| ≤ 8 * (N : ℝ) * Real.sqrt (d : ℝ) := by
    have hmul_id :
        (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) *
        (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T)) =
          (N : ℝ) * Real.sqrt (d : ℝ) := by
      have hexp : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_Rpos.le
      have hd14 : (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (d : ℝ) := by
        rw [← Real.rpow_add hd_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      calc _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp T * Real.exp (-T)) := by ring
        _ = (N : ℝ) * Real.sqrt (d : ℝ) * 1 := by rw [hsqN, hd14, hexp]
        _ = (N : ℝ) * Real.sqrt (d : ℝ) := mul_one _
    rcases le_total 0 T with hT | hT
    · obtain ⟨γ, hγJ, hγne, hp, hn⟩ := pigeonhole_minkowski_ge_zero hd J hJ T hT
      refine ⟨γ, hγJ, hγne, hp,
        by nlinarith [show (0 : ℝ) ≤ Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T) by positivity], ?_⟩
      rw [abs_mul]
      calc |embPos hd0 (γ : QuadK d)| * |embNeg hd0 (γ : QuadK d)|
          ≤ (8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) *
            (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T)) :=
            mul_le_mul hp hn (abs_nonneg _) (by positivity)
        _ = 8 * ((Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) *
            (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T))) := by ring
        _ = 8 * (N : ℝ) * Real.sqrt (d : ℝ) := by rw [hmul_id]; ring
    · let J' : Ideal (QuadO d) := J.map (conjO (d := d)).toRingHom
      have hJ'_norm : J'.absNorm = N := absNorm_map_conjO J
      have hJ'_ne : J' ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hJ'_norm
        omega
      obtain ⟨γ', hγ'J, hγ'ne, hp', hn'⟩ := pigeonhole_minkowski_ge_zero hd J' hJ'_ne (-T) (by linarith)
      rw [hJ'_norm] at hp' hn'
      rw [neg_neg] at hn'
      let γ : QuadO d := (conjO (d := d)).symm γ'
      have hγJ : γ ∈ J := by
        rcases (Ideal.mem_map_iff_of_surjective _ (conjO (d := d)).surjective).mp hγ'J with ⟨x, hxJ, hxeq⟩
        have : γ = x := by
          dsimp only [γ]
          rw [← hxeq]
          exact (conjO (d := d)).symm_apply_apply x
        rwa [this]
      have hγne : γ ≠ 0 := by
        intro h0
        apply hγ'ne
        have := congrArg (conjO (d := d)) h0
        simpa [γ] using this
      have hγ_pos : embPos hd0 (γ : QuadK d) = embNeg hd0 (γ' : QuadK d) := embPos_conj hd0 (γ' : QuadK d)
      have hγ_neg : embNeg hd0 (γ : QuadK d) = embPos hd0 (γ' : QuadK d) := embNeg_conj hd0 (γ' : QuadK d)
      refine ⟨γ, hγJ, hγne, ?_, ?_, ?_⟩
      · rw [hγ_pos]
        nlinarith [show (0 : ℝ) ≤ Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T by positivity]
      · rw [hγ_neg]; exact hp'
      · rw [abs_mul, hγ_pos, hγ_neg]
        calc |embNeg hd0 (γ' : QuadK d)| * |embPos hd0 (γ' : QuadK d)|
            ≤ (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) *
              (8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T)) :=
              mul_le_mul hn' hp' (abs_nonneg _) (by positivity)
          _ = 8 * ((Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) *
              (Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T))) := by ring
          _ = 8 * (N : ℝ) * Real.sqrt (d : ℝ) := by rw [hmul_id]; ring
  obtain ⟨γ, hγJ, hγne, hp, hn, hprod⟩ := hex
  refine ⟨γ, hγJ, hγne, hprod, ?_⟩
  have hnorm_ge : (N : ℝ) ≤ |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)| := by
    rw [← absNorm_span_eq_abs_emb_mul hd0 γ]
    have hdvd : J.absNorm ∣ (Ideal.span ({γ} : Set (QuadO d))).absNorm :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr hγJ)
    have hpos_span : 0 < (Ideal.span ({γ} : Set (QuadO d))).absNorm := by
      refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
      simp [hγne]
    exact_mod_cast Nat.le_of_dvd hpos_span hdvd
  have hp_pos : 0 < |embPos hd0 (γ : QuadK d)| := by
    rw [abs_pos]
    intro h0
    rw [h0, zero_mul, abs_zero] at hnorm_ge
    linarith only [hN_Rpos, hnorm_ge]
  have hn_pos : 0 < |embNeg hd0 (γ : QuadK d)| := by
    rw [abs_pos]
    intro h0
    rw [h0, mul_zero, abs_zero] at hnorm_ge
    linarith only [hN_Rpos, hnorm_ge]
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_Rpos.le
  have hd14_sq : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (d : ℝ) := by
    rw [sq, ← Real.rpow_add hd_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hratio_ub : |embPos hd0 (γ : QuadK d)| / |embNeg hd0 (γ : QuadK d)| ≤
      64 * Real.sqrt (d : ℝ) * Real.exp (2 * T) := by
    have h1 : |embPos hd0 (γ : QuadK d)| ^ 2 ≤ 64 * (N : ℝ) * Real.sqrt (d : ℝ) * Real.exp (2 * T) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
      have hrew : (8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp T) ^ 2 =
          64 * (Real.sqrt (N : ℝ) ^ 2) * (((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2) * (Real.exp T * Real.exp T) := by ring
      rw [hrew, hsqN, hd14_sq, ← Real.exp_add, show T + T = 2 * T by ring] at hsq
      linarith only [hsq]
    have h2 : |embPos hd0 (γ : QuadK d)| / |embNeg hd0 (γ : QuadK d)| =
        |embPos hd0 (γ : QuadK d)| ^ 2 / |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)| := by
      rw [abs_mul, sq]
      field_simp [hp_pos.ne', hn_pos.ne']
    rw [h2]
    calc |embPos hd0 (γ : QuadK d)| ^ 2 / |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)|
        ≤ (64 * (N : ℝ) * Real.sqrt (d : ℝ) * Real.exp (2 * T)) / (N : ℝ) :=
          div_le_div₀ (by positivity) h1 hN_Rpos hnorm_ge
      _ = 64 * Real.sqrt (d : ℝ) * Real.exp (2 * T) := by field_simp [hN_Rpos.ne']
  have hratio_lb : (64 * Real.sqrt (d : ℝ))⁻¹ * Real.exp (2 * T) ≤
      |embPos hd0 (γ : QuadK d)| / |embNeg hd0 (γ : QuadK d)| := by
    have h1 : |embNeg hd0 (γ : QuadK d)| ^ 2 ≤ 64 * (N : ℝ) * Real.sqrt (d : ℝ) * Real.exp (-2 * T) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hn 2
      have hrew : (8 * Real.sqrt (N : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-T)) ^ 2 =
          64 * (Real.sqrt (N : ℝ) ^ 2) * (((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2) * (Real.exp (-T) * Real.exp (-T)) := by ring
      rw [hrew, hsqN, hd14_sq, ← Real.exp_add, show -T + -T = -2 * T by ring] at hsq
      linarith only [hsq]
    have h2 : |embNeg hd0 (γ : QuadK d)| / |embPos hd0 (γ : QuadK d)| =
        |embNeg hd0 (γ : QuadK d)| ^ 2 / |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)| := by
      rw [abs_mul, sq]
      field_simp [hp_pos.ne', hn_pos.ne']
    have hinv_ub : |embNeg hd0 (γ : QuadK d)| / |embPos hd0 (γ : QuadK d)| ≤
        64 * Real.sqrt (d : ℝ) * Real.exp (-2 * T) := by
      rw [h2]
      calc |embNeg hd0 (γ : QuadK d)| ^ 2 / |embPos hd0 (γ : QuadK d) * embNeg hd0 (γ : QuadK d)|
          ≤ (64 * (N : ℝ) * Real.sqrt (d : ℝ) * Real.exp (-2 * T)) / (N : ℝ) :=
            div_le_div₀ (by positivity) h1 hN_Rpos hnorm_ge
        _ = 64 * Real.sqrt (d : ℝ) * Real.exp (-2 * T) := by field_simp [hN_Rpos.ne']
    have hrec := inv_anti₀ (div_pos hn_pos hp_pos) hinv_ub
    rw [inv_div] at hrec
    have hrhs : (64 * Real.sqrt (d : ℝ) * Real.exp (-2 * T))⁻¹ =
        (64 * Real.sqrt (d : ℝ))⁻¹ * Real.exp (2 * T) := by
      rw [mul_inv, show (-2 : ℝ) * T = -(2 * T) by ring, Real.exp_neg, inv_inv]
    linarith only [hrec, hrhs]
  have hlog_ub : Real.log (|embPos hd0 (γ : QuadK d)| / |embNeg hd0 (γ : QuadK d)|) ≤
      2 * T + (1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log 8 := by
    have h := Real.log_le_log (div_pos hp_pos hn_pos) hratio_ub
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hd_pos).ne',
      Real.log_exp, Real.log_sqrt hd_pos.le,
      show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hlog_lb : 2 * T - (1 / 2 : ℝ) * Real.log (d : ℝ) - 2 * Real.log 8 ≤
      Real.log (|embPos hd0 (γ : QuadK d)| / |embNeg hd0 (γ : QuadK d)|) := by
    have h := Real.log_le_log (by positivity) hratio_lb
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hd_pos).ne',
      Real.log_exp, Real.log_sqrt hd_pos.le,
      show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  rw [abs_le]
  constructor <;> linarith only [hlog_ub, hlog_lb]

-- Section 5: Split primes, log-ratio, EV separation, and main bound

noncomputable def logRatio (hd : 0 ≤ d) (α : QuadO d) : ℝ :=
  (1 / 2 : ℝ) * Real.log (|embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)|)

lemma embPos_ne_zero (hd : 0 ≤ d) {α : QuadO d} (hα : α ≠ 0) :
    embPos hd (α : QuadK d) ≠ 0 := by
  have hK : (α : QuadK d) ≠ 0 := by
    intro h0; apply hα; exact Subtype.ext h0
  exact map_ne_zero_of_mem_nonZeroDivisors (embPos hd) (RingHom.injective _)
    (mem_nonZeroDivisors_of_ne_zero hK)

lemma embNeg_ne_zero (hd : 0 ≤ d) {α : QuadO d} (hα : α ≠ 0) :
    embNeg hd (α : QuadK d) ≠ 0 := by
  have hK : (α : QuadK d) ≠ 0 := by
    intro h0; apply hα; exact Subtype.ext h0
  exact map_ne_zero_of_mem_nonZeroDivisors (embNeg hd) (RingHom.injective _)
    (mem_nonZeroDivisors_of_ne_zero hK)

lemma logRatio_mul (hd : 0 ≤ d) {α β : QuadO d} (hα : α ≠ 0) (hβ : β ≠ 0) :
    logRatio hd (α * β) = logRatio hd α + logRatio hd β := by
  unfold logRatio
  have hm : ((α * β : QuadO d) : QuadK d) = (α : QuadK d) * (β : QuadK d) :=
    map_mul (algebraMap (QuadO d) (QuadK d)) α β
  rw [hm, map_mul, map_mul, abs_mul, abs_mul, mul_div_mul_comm]
  have hp1 : |embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)| ≠ 0 :=
    div_ne_zero (abs_ne_zero.mpr (embPos_ne_zero hd hα)) (abs_ne_zero.mpr (embNeg_ne_zero hd hα))
  have hp2 : |embPos hd (β : QuadK d)| / |embNeg hd (β : QuadK d)| ≠ 0 :=
    div_ne_zero (abs_ne_zero.mpr (embPos_ne_zero hd hβ)) (abs_ne_zero.mpr (embNeg_ne_zero hd hβ))
  rw [Real.log_mul hp1 hp2]
  ring

lemma logRatio_conj (hd : 0 ≤ d) (α : QuadO d) :
    logRatio hd (conjO α) = -logRatio hd α := by
  unfold logRatio
  change (1 / 2 : ℝ) * Real.log (|embPos hd (conjRingHom (α : QuadK d))| /
      |embNeg hd (conjRingHom (α : QuadK d))|) = _
  rw [embPos_conj, embNeg_conj,
    show |embNeg hd (α : QuadK d)| / |embPos hd (α : QuadK d)| =
      (|embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)|)⁻¹ by rw [inv_div],
    Real.log_inv]
  ring

lemma logRatio_natCast (hd : 0 ≤ d) {n : ℕ} (hn : n ≠ 0) :
    logRatio hd (n : QuadO d) = 0 := by
  unfold logRatio
  have h1 : embPos hd (((n : QuadO d) : QuadK d)) = (n : ℝ) := by
    change embPos hd (n : QuadK d) = (n : ℝ); exact map_natCast (embPos hd) n
  have h2 : embNeg hd (((n : QuadO d) : QuadK d)) = (n : ℝ) := by
    change embNeg hd (n : QuadK d) = (n : ℝ); exact map_natCast (embNeg hd) n
  rw [h1, h2, div_self (abs_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)), Real.log_one, mul_zero]

lemma logRatio_unit_inv (hd : 0 ≤ d) (u : (QuadO d)ˣ) :
    logRatio hd ((u⁻¹ : (QuadO d)ˣ) : QuadO d) = -logRatio hd (u : QuadO d) := by
  have h1 : logRatio hd (((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (u : QuadO d)) =
      logRatio hd ((u⁻¹ : (QuadO d)ˣ) : QuadO d) + logRatio hd (u : QuadO d) :=
    logRatio_mul hd u⁻¹.ne_zero u.ne_zero
  have h2 : (((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (u : QuadO d)) = ((1 : ℕ) : QuadO d) := by
    simp
  rw [h2, logRatio_natCast hd one_ne_zero] at h1
  linarith

lemma abs_embPos_eq_sqrt_mul_exp (hd : 0 ≤ d) {α : QuadO d} (hα : α ≠ 0) :
    |embPos hd (α : QuadK d)| =
      Real.sqrt (Ideal.absNorm (Ideal.span ({α} : Set (QuadO d))) : ℝ) * Real.exp (logRatio hd α) := by
  have hp : 0 < |embPos hd (α : QuadK d)| := abs_pos.mpr (embPos_ne_zero hd hα)
  have hn : 0 < |embNeg hd (α : QuadK d)| := abs_pos.mpr (embNeg_ne_zero hd hα)
  rw [absNorm_span_eq_abs_emb_mul hd α, abs_mul]
  unfold logRatio
  rw [show (1 / 2 : ℝ) * Real.log (|embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)|) =
      Real.log (Real.sqrt (|embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)|)) by
      rw [Real.log_sqrt (div_nonneg hp.le hn.le)]; ring]
  rw [Real.exp_log (Real.sqrt_pos.mpr (div_pos hp hn)), ← Real.sqrt_mul (mul_nonneg hp.le hn.le)]
  have hrew : |embPos hd (α : QuadK d)| * |embNeg hd (α : QuadK d)| *
      (|embPos hd (α : QuadK d)| / |embNeg hd (α : QuadK d)|) =
      |embPos hd (α : QuadK d)| * |embPos hd (α : QuadK d)| := by
    field_simp [hn.ne']
  rw [hrew, Real.sqrt_mul_self hp.le]

lemma abs_embNeg_eq_sqrt_mul_exp (hd : 0 ≤ d) {α : QuadO d} (hα : α ≠ 0) :
    |embNeg hd (α : QuadK d)| =
      Real.sqrt (Ideal.absNorm (Ideal.span ({α} : Set (QuadO d))) : ℝ) * Real.exp (-logRatio hd α) := by
  have hc := abs_embPos_eq_sqrt_mul_exp hd (α := conjO α) (by
    intro h0; apply hα; exact (conjO (d := d)).injective (by simpa using h0))
  have h1 : embPos hd ((conjO α : QuadO d) : QuadK d) = embNeg hd (α : QuadK d) :=
    embPos_conj hd (α : QuadK d)
  have h2 : Ideal.span ({conjO α} : Set (QuadO d)) =
      (Ideal.span ({α} : Set (QuadO d))).map (conjO (d := d)).toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [h1, h2, absNorm_map_conjO, logRatio_conj] at hc
  exact hc

lemma split_prime_data {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hndvd : ¬ ((p : ℤ) ∣ d))
    (hsq : ∃ a : ZMod p, a ^ 2 = (d : ZMod p)) :
    ∃ P : Ideal (QuadO d),
      P ≠ ⊥ ∧
      P.absNorm = p ∧
      P * P.map (conjO (d := d)).toRingHom = Ideal.span {(p : QuadO d)} ∧
      IsCoprime P (P.map (conjO (d := d)).toRingHom) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₀, ha₀⟩ := hsq
  let a : ℤ := (a₀.val : ℤ)
  have ha_mod : (a : ZMod p) = a₀ := by
    dsimp only [a]
    simp
  have hp_dvd_sub : (p : ℤ) ∣ a ^ 2 - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha_mod, ha₀, sub_self]
  have hp_ndvd_a : ¬ ((p : ℤ) ∣ a) := by
    intro hpa
    apply hndvd
    rcases hp_dvd_sub with ⟨k, hk⟩
    rcases hpa with ⟨m, hm⟩
    exact ⟨m ^ 2 * p - k, by rw [hm] at hk; ring_nf at hk ⊢; linarith⟩
  have hcop_2a : IsCoprime (p : ℤ) (-2 * a) := by
    have hndvd2a : ¬ (p ∣ (2 * a).natAbs) := by
      intro hdiv
      rw [Int.natAbs_mul] at hdiv
      rcases hp.dvd_mul.mp hdiv with h2 | ha
      · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega
      · apply hp_ndvd_a
        exact (Int.ofNat_dvd.mpr ha).trans Int.natAbs_dvd_self
    have hcop_nat : Nat.Coprime p (2 * a).natAbs := hp.coprime_iff_not_dvd.mpr hndvd2a
    have hgcd : Int.gcd (p : ℤ) (-2 * a) = 1 := by
      change Nat.gcd p (-2 * a).natAbs = 1
      have : (-2 * a).natAbs = (2 * a).natAbs := by
        rw [show -2 * a = -(2 * a) by ring, Int.natAbs_neg]
      rw [this]
      exact hcop_nat
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  let P : Ideal (QuadO d) := Ideal.span {(p : QuadO d), rootO d - (a : QuadO d)}
  let Pbar : Ideal (QuadO d) := P.map (conjO (d := d)).toRingHom
  have hPbar_eq : Pbar = Ideal.span {(p : QuadO d), -rootO d - (a : QuadO d)} := by
    dsimp only [Pbar, P]
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact map_natCast (conjO (d := d)).toRingHom p
      · right
        change conjO (rootO d - (a : QuadO d)) = -rootO d - (a : QuadO d)
        rw [map_sub, conjO_rootO, map_intCast]
    · rintro (rfl | rfl)
      · exact ⟨(p : QuadO d), Or.inl rfl, map_natCast _ p⟩
      · exact ⟨rootO d - (a : QuadO d), Or.inr rfl, by
          change conjO (rootO d - (a : QuadO d)) = -rootO d - (a : QuadO d)
          rw [map_sub, conjO_rootO, map_intCast]⟩
  obtain ⟨u, v, huv⟩ := hcop_2a
  have hcop : IsCoprime P Pbar := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have hp_mem : (p : QuadO d) ∈ P ⊔ Pbar :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
    have h1_mem : rootO d - (a : QuadO d) ∈ P ⊔ Pbar :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have h2_mem : -rootO d - (a : QuadO d) ∈ P ⊔ Pbar := by
      refine Ideal.mem_sup_right ?_
      rw [hPbar_eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h2a_mem : ((-2 * a : ℤ) : QuadO d) ∈ P ⊔ Pbar := by
      have hadd := Submodule.add_mem (P ⊔ Pbar) h1_mem h2_mem
      have heq : (rootO d - (a : QuadO d)) + (-rootO d - (a : QuadO d)) = ((-2 * a : ℤ) : QuadO d) := by
        push_cast; ring
      rwa [heq] at hadd
    have hone : (1 : QuadO d) = (u : QuadO d) * (p : QuadO d) + (v : QuadO d) * ((-2 * a : ℤ) : QuadO d) := by
      have : ((u * (p : ℤ) + v * (-2 * a) : ℤ) : QuadO d) = (1 : QuadO d) := by
        rw [huv]; simp
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at this
      exact this.symm
    rw [hone]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ hp_mem) (Ideal.mul_mem_left _ _ h2a_mem)
  have hmul_eq : P * Pbar = Ideal.span {(p : QuadO d)} := by
    apply le_antisymm
    · rw [hPbar_eq]
      dsimp only [P]
      rw [Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨y, hy, z, hz, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rcases hp_dvd_sub with ⟨k, hk⟩
        have hcalc : (rootO d - (a : QuadO d)) * (-rootO d - (a : QuadO d)) =
            (p : QuadO d) * (k : QuadO d) := by
          have h1 : (rootO d - (a : QuadO d)) * (-rootO d - (a : QuadO d)) =
              ((a : QuadO d) ^ 2 - (rootO d) ^ 2) := by ring
          rw [h1, rootO_sq]
          have h2 : ((a ^ 2 - d : ℤ) : QuadO d) = ((p * k : ℤ) : QuadO d) := by rw [hk]
          push_cast at h2
          exact h2
        change (rootO d - (a : QuadO d)) * (-rootO d - (a : QuadO d)) ∈ Ideal.span {(p : QuadO d)}
        rw [hcalc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem]
      have hpP : (p : QuadO d) ∈ P := Ideal.subset_span (Set.mem_insert _ _)
      have hpPbar : (p : QuadO d) ∈ Pbar := by
        rw [hPbar_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
      have hrP : rootO d - (a : QuadO d) ∈ P :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hrPbar : -rootO d - (a : QuadO d) ∈ Pbar := by
        rw [hPbar_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hdecomp : (p : QuadO d) =
          (u : QuadO d) * ((p : QuadO d) * (p : QuadO d)) +
          (v : QuadO d) * ((rootO d - (a : QuadO d)) * (p : QuadO d)) +
          (v : QuadO d) * ((p : QuadO d) * (-rootO d - (a : QuadO d))) := by
        have h1 : ((u * (p : ℤ) + v * (-2 * a) : ℤ) : QuadO d) = (1 : QuadO d) := by
          rw [huv]; simp
        push_cast at h1
        calc (p : QuadO d) = (p : QuadO d) * 1 := (mul_one _).symm
          _ = (p : QuadO d) * ((u : QuadO d) * (p : QuadO d) + (v : QuadO d) * (-2 * (a : QuadO d))) := by
              rw [← h1]
          _ = _ := by ring
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpP hpPbar)
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hrP hpPbar)
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpP hrPbar)
  have hPnorm : P.absNorm = p := by
    have hsq_eq : P.absNorm ^ 2 = p ^ 2 := by
      calc P.absNorm ^ 2 = P.absNorm * P.absNorm := sq _
        _ = P.absNorm * Pbar.absNorm := by rw [absNorm_map_conjO]
        _ = (P * Pbar).absNorm := (map_mul Ideal.absNorm P Pbar).symm
        _ = (Ideal.span {(p : QuadO d)}).absNorm := by rw [hmul_eq]
        _ = p ^ 2 := by rw [Ideal.absNorm_span_natCast, finrank_quadO]
    nlinarith [sq P.absNorm, sq p]
  have hPne : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hPnorm
    exact hp.ne_zero hPnorm.symm
  exact ⟨P, hPne, hPnorm, hmul_eq, hcop⟩

lemma split_prime_cube_ne {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    {P₁ P₂ : Ideal (QuadO d)}
    (hP₁_norm : P₁.absNorm = p₁)
    (hP₁_mul : P₁ * P₁.map (conjO (d := d)).toRingHom = Ideal.span {(p₁ : QuadO d)})
    (hP₁_cop : IsCoprime P₁ (P₁.map (conjO (d := d)).toRingHom))
    (hP₂_mul : P₂ * P₂.map (conjO (d := d)).toRingHom = Ideal.span {(p₂ : QuadO d)}) :
    P₁ ^ 3 * (P₂.map (conjO (d := d)).toRingHom) ^ 3 ≠
      (P₁.map (conjO (d := d)).toRingHom) ^ 3 * P₂ ^ 3 := by
  intro heq
  have hp1_in : (p₁ : QuadO d) ∈ P₁ := by
    have hle : Ideal.span {(p₁ : QuadO d)} ≤ P₁ := by
      rw [← hP₁_mul]; exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  have hp2_in : (p₂ : QuadO d) ∈ P₂ := by
    have hle : Ideal.span {(p₂ : QuadO d)} ≤ P₂ := by
      rw [← hP₂_mul]; exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  have hcop12 : IsCoprime P₁ P₂ := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have hnat_cop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hint_cop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr hnat_cop
    obtain ⟨u, v, huv⟩ := hint_cop
    have hone : (1 : QuadO d) = (u : QuadO d) * (p₁ : QuadO d) + (v : QuadO d) * (p₂ : QuadO d) := by
      have : ((u * (p₁ : ℤ) + v * (p₂ : ℤ) : ℤ) : QuadO d) = (1 : QuadO d) := by
        rw [huv]; simp
      push_cast at this
      exact this.symm
    rw [hone]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left hp1_in))
      (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right hp2_in))
  have hcop_rhs : IsCoprime P₁ ((P₁.map (conjO (d := d)).toRingHom) ^ 3 * P₂ ^ 3) :=
    (hP₁_cop.pow_right).mul_right (hcop12.pow_right)
  have hle_lhs : P₁ ^ 3 * (P₂.map (conjO (d := d)).toRingHom) ^ 3 ≤ P₁ := by
    calc P₁ ^ 3 * (P₂.map (conjO (d := d)).toRingHom) ^ 3
        ≤ P₁ ^ 3 := Ideal.mul_le_left
      _ = P₁ * P₁ ^ 2 := by ring
      _ ≤ P₁ := Ideal.mul_le_left
  rw [heq] at hle_lhs
  have htop : P₁ = ⊤ := by
    have hsup : P₁ ⊔ ((P₁.map (conjO (d := d)).toRingHom) ^ 3 * P₂ ^ 3) = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp hcop_rhs
    rwa [sup_eq_left.mpr hle_lhs] at hsup
  rw [htop, Ideal.absNorm_top] at hP₁_norm
  have := hp₁.two_le
  omega

lemma ev_separation (hd_sq : Squarefree d) (hd : 1 < d)
    {p₀ p₁ p₂ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁_lt : (p₁ : ℝ) < ((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ))
    (hp₂_lt : (p₂ : ℝ) < ((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ))
    {P₀ P₁ P₂ : Ideal (QuadO d)}
    (hP₀_mul : P₀ * P₀.map (conjO (d := d)).toRingHom = Ideal.span {(p₀ : QuadO d)})
    (hP₁_norm : P₁.absNorm = p₁)
    (hP₁_mul : P₁ * P₁.map (conjO (d := d)).toRingHom = Ideal.span {(p₁ : QuadO d)})
    (hP₁_cop : IsCoprime P₁ (P₁.map (conjO (d := d)).toRingHom))
    (hP₂_norm : P₂.absNorm = p₂)
    (hP₂_mul : P₂ * P₂.map (conjO (d := d)).toRingHom = Ideal.span {(p₂ : QuadO d)})
    {α₁ α₂ : QuadO d}
    (hα₁ : Ideal.span ({α₁} : Set (QuadO d)) = P₁ ^ 3 * (P₀.map (conjO (d := d)).toRingHom) ^ 3)
    (hα₂ : Ideal.span ({α₂} : Set (QuadO d)) = P₂ ^ 3 * (P₀.map (conjO (d := d)).toRingHom) ^ 3)
    (u : (QuadO d)ˣ) :
    (1 / 4 : ℝ) < |(logRatio (by omega) α₁ - logRatio (by omega) α₂) -
      logRatio (by omega) (u : QuadO d)| := by
  have hd0 : 0 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hd_Rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_abs : (d.natAbs : ℝ) = (d : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd0]
  by_contra hle
  push Not at hle
  set δ : ℝ := (logRatio hd0 α₁ - logRatio hd0 α₂) - logRatio hd0 (u : QuadO d)
  set P₀bar := P₀.map (conjO (d := d)).toRingHom
  set P₁bar := P₁.map (conjO (d := d)).toRingHom
  set P₂bar := P₂.map (conjO (d := d)).toRingHom
  have hP₀_norm : P₀.absNorm = p₀ := by
    have hsq : P₀.absNorm ^ 2 = p₀ ^ 2 := by
      calc P₀.absNorm ^ 2 = P₀.absNorm * P₀bar.absNorm := by rw [sq, absNorm_map_conjO]
        _ = (P₀ * P₀bar).absNorm := (map_mul Ideal.absNorm P₀ P₀bar).symm
        _ = (Ideal.span {(p₀ : QuadO d)}).absNorm := by rw [hP₀_mul]
        _ = p₀ ^ 2 := by rw [Ideal.absNorm_span_natCast, finrank_quadO]
    nlinarith [sq P₀.absNorm, sq p₀]
  have hα₁_ne : α₁ ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hα₁
    have := congrArg Ideal.absNorm hα₁
    simp only [Ideal.absNorm_bot, map_mul, map_pow, hP₁_norm, P₀bar, absNorm_map_conjO, hP₀_norm] at this
    exact mul_ne_zero (pow_ne_zero 3 hp₁.ne_zero) (pow_ne_zero 3 hp₀.ne_zero) this.symm
  have hα₂_ne : α₂ ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hα₂
    have := congrArg Ideal.absNorm hα₂
    simp only [Ideal.absNorm_bot, map_mul, map_pow, hP₂_norm, P₀bar, absNorm_map_conjO, hP₀_norm] at this
    exact mul_ne_zero (pow_ne_zero 3 hp₂.ne_zero) (pow_ne_zero 3 hp₀.ne_zero) this.symm
  set η : QuadO d := ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * α₁ * conjO α₂
  have hmap_bar : ∀ I : Ideal (QuadO d), (I.map (conjO (d := d)).toRingHom).map (conjO (d := d)).toRingHom = I := by
    intro I
    rw [Ideal.map_map]
    have hid : (conjO (d := d)).toRingHom.comp (conjO (d := d)).toRingHom = RingHom.id (QuadO d) := by
      ext x; exact conjRingHom_invol (x : QuadK d)
    rw [hid, Ideal.map_id]
  have hspan_conj_α₂ : Ideal.span ({conjO α₂} : Set (QuadO d)) = P₂bar ^ 3 * P₀ ^ 3 := by
    have h1 : Ideal.span ({conjO α₂} : Set (QuadO d)) =
        (Ideal.span ({α₂} : Set (QuadO d))).map (conjO (d := d)).toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [h1, hα₂, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hmap_bar P₀]
  have hspan_η : Ideal.span ({η} : Set (QuadO d)) =
      Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} * (P₁ ^ 3 * P₂bar ^ 3) := by
    have hu_span : Ideal.span ({((u⁻¹ : (QuadO d)ˣ) : QuadO d)} : Set (QuadO d)) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr u⁻¹.isUnit
    have h1 : Ideal.span ({η} : Set (QuadO d)) =
        Ideal.span ({α₁} : Set (QuadO d)) * Ideal.span ({conjO α₂} : Set (QuadO d)) := by
      dsimp only [η]
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        hu_span, Ideal.top_mul]
    rw [h1, hα₁, hspan_conj_α₂]
    have hp03 : (P₀ * P₀bar) ^ 3 = Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} := by
      rw [hP₀_mul, Ideal.span_singleton_pow]
      push_cast
      rfl
    rw [← hp03]
    ring
  have hη_mem : η ∈ Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} := by
    have hle : Ideal.span ({η} : Set (QuadO d)) ≤ Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} := by
      rw [hspan_η]; exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨β, hβ_eq⟩ := Ideal.mem_span_singleton.mp hη_mem
  have hp0_ne : Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} ≠ (⊥ : Ideal (QuadO d)) := by
    intro hbot
    have := congrArg Ideal.absNorm hbot
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_bot, finrank_quadO] at this
    exact pow_ne_zero 2 (pow_ne_zero 3 hp₀.ne_zero) this
  have hspan_β : Ideal.span ({β} : Set (QuadO d)) = P₁ ^ 3 * P₂bar ^ 3 := by
    have hmul : Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} * Ideal.span ({β} : Set (QuadO d)) =
        Ideal.span {((p₀ ^ 3 : ℕ) : QuadO d)} * (P₁ ^ 3 * P₂bar ^ 3) := by
      rw [Ideal.span_singleton_mul_span_singleton, ← hβ_eq, hspan_η]
    exact mul_left_cancel₀ hp0_ne hmul
  have hβ_norm : (Ideal.span ({β} : Set (QuadO d))).absNorm = p₁ ^ 3 * p₂ ^ 3 := by
    rw [hspan_β, map_mul, map_pow, map_pow, hP₁_norm, absNorm_map_conjO, hP₂_norm]
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero, Ideal.absNorm_bot] at hβ_norm
    exact mul_ne_zero (pow_ne_zero 3 hp₁.ne_zero) (pow_ne_zero 3 hp₂.ne_zero) hβ_norm.symm
  have hlog_β : logRatio hd0 β = δ := by
    have h1 : logRatio hd0 η = logRatio hd0 ((p₀ ^ 3 : ℕ) : QuadO d) + logRatio hd0 β := by
      rw [hβ_eq]
      exact logRatio_mul hd0 (Nat.cast_ne_zero.mpr (pow_ne_zero 3 hp₀.ne_zero)) hβ_ne
    rw [logRatio_natCast hd0 (pow_ne_zero 3 hp₀.ne_zero), zero_add] at h1
    have h2 : logRatio hd0 η = δ := by
      dsimp only [η, δ]
      have hconj_ne : conjO α₂ ≠ 0 := fun h0 =>
        hα₂_ne ((conjO (d := d)).injective (by simpa using h0))
      rw [logRatio_mul hd0 (mul_ne_zero u⁻¹.ne_zero hα₁_ne) hconj_ne,
        logRatio_mul hd0 u⁻¹.ne_zero hα₁_ne, logRatio_unit_inv, logRatio_conj]
      ring
    linarith only [h1, h2]
  have hpos_β := abs_embPos_eq_sqrt_mul_exp hd0 hβ_ne
  have hneg_β := abs_embNeg_eq_sqrt_mul_exp hd0 hβ_ne
  rw [hβ_norm, hlog_β] at hpos_β hneg_β
  have hp12_lt : ((p₁ ^ 3 * p₂ ^ 3 : ℕ) : ℝ) < (d : ℝ) / 8 := by
    rw [hd_abs] at hp₁_lt hp₂_lt
    push_cast
    have h1 : (p₁ : ℝ) ^ (3 : ℕ) < (((d : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hp₁_lt (Nat.cast_nonneg _) (by decide)
    have h2 : (p₂ : ℝ) ^ (3 : ℕ) < (((d : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hp₂_lt (Nat.cast_nonneg _) (by decide)
    have hpow : (((d : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) * (((d : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) =
        (d : ℝ) / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      norm_num
    have hprod := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    linarith only [hprod, hpow]
  have hsqrt_lt : Real.sqrt ((p₁ ^ 3 * p₂ ^ 3 : ℕ) : ℝ) < Real.sqrt (d : ℝ) / Real.sqrt 8 := by
    rw [← Real.sqrt_div hd_Rpos.le]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hp12_lt
  have h73_lt : (7 / 3 : ℝ) < Real.sqrt 8 := by
    have hsq : (7 / 3 : ℝ) ^ 2 < Real.sqrt 8 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    nlinarith [Real.sqrt_nonneg 8]
  have hexp_le : Real.exp δ + Real.exp (-δ) ≤ 7 / 3 := exp_add_exp_neg_le_seven_thirds hle
  have hsum_lt : |embPos hd0 (β : QuadK d)| + |embNeg hd0 (β : QuadK d)| < Real.sqrt (d : ℝ) := by
    rw [hpos_β, hneg_β, ← mul_add]
    have h1 : Real.sqrt ((p₁ ^ 3 * p₂ ^ 3 : ℕ) : ℝ) * (Real.exp δ + Real.exp (-δ)) ≤
        Real.sqrt ((p₁ ^ 3 * p₂ ^ 3 : ℕ) : ℝ) * (7 / 3) :=
      mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt ((p₁ ^ 3 * p₂ ^ 3 : ℕ) : ℝ) * (7 / 3) <
        (Real.sqrt (d : ℝ) / Real.sqrt 8) * (7 / 3) :=
      mul_lt_mul_of_pos_right hsqrt_lt (by norm_num)
    have h3 : (Real.sqrt (d : ℝ) / Real.sqrt 8) * (7 / 3) <
        (Real.sqrt (d : ℝ) / Real.sqrt 8) * Real.sqrt 8 :=
      mul_lt_mul_of_pos_left h73_lt (div_pos (Real.sqrt_pos.mpr hd_Rpos) (Real.sqrt_pos.mpr (by norm_num)))
    have h4 : (Real.sqrt (d : ℝ) / Real.sqrt 8) * Real.sqrt 8 = Real.sqrt (d : ℝ) :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne'
    linarith only [h1, h2, h3, h4]
  obtain ⟨y, hy⟩ := emb_sub_eq_int_mul_sqrt hd_sq hd_pos β
  have hy_lt : |(y : ℝ)| * Real.sqrt (d : ℝ) < Real.sqrt (d : ℝ) := by
    have h1 : |(y : ℝ)| * Real.sqrt (d : ℝ) = |embPos hd0 (β : QuadK d) - embNeg hd0 (β : QuadK d)| := by
      rw [hy, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hd_Rpos)]
    have h2 : |embPos hd0 (β : QuadK d) - embNeg hd0 (β : QuadK d)| ≤
        |embPos hd0 (β : QuadK d)| + |embNeg hd0 (β : QuadK d)| := by
      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith only [h1, h2, hsum_lt]
  have hy_lt1 : |(y : ℝ)| < 1 := by
    have hsq : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_Rpos
    nlinarith only [hy_lt, hsq]
  have hy0 : y = 0 := by
    have h1 : |y| < 1 := by exact_mod_cast hy_lt1
    rcases abs_lt.mp h1 with ⟨ha, hb⟩
    omega
  rw [hy0, Int.cast_zero, zero_mul] at hy
  have hemb_eq : embPos hd0 (β : QuadK d) = embNeg hd0 (β : QuadK d) := sub_eq_zero.mp hy
  have hconj_β : conjO β = β := conjO_eq_self_of_emb_eq hd_pos hemb_eq
  have heq_ideals : P₁ ^ 3 * P₂bar ^ 3 = P₁bar ^ 3 * P₂ ^ 3 := by
    have h1 : (Ideal.span ({β} : Set (QuadO d))).map (conjO (d := d)).toRingHom =
        Ideal.span ({β} : Set (QuadO d)) := by
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {conjO β} = _
      rw [hconj_β]
    rw [hspan_β, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hmap_bar P₂] at h1
    exact h1.symm
  exact split_prime_cube_ne hp₁ hp₂ hne hP₁_norm hP₁_mul hP₁_cop hP₂_mul heq_ideals

lemma h3_fixed_d (hd_sq : Squarefree d) (hd : 1 < d) :
    (Nat.card {x : ClassGroup (QuadO d) // x ^ 3 = 1} : ℝ) *
    ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).filter
      (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
    2000 * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) ^ 2 := by
  have hd0 : 0 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hd_Rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hd_abs : (d.natAbs : ℝ) = (d : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd0]
  rw [hd_abs, ← Real.sqrt_eq_rpow]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  set Z : ℕ := Nat.floor (((d : ℝ) / 8) ^ (1 / 6 : ℝ))
  set S : Finset ℕ := (Nat.primesBelow Z).filter
    (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))
  set M : ℕ := Nat.floor (8 * Real.sqrt (d : ℝ))
  have hM_ge1 : 1 ≤ M := by
    refine Nat.le_floor ?_
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    push_cast
    linarith only [hsq1]
  have hM_le : (M : ℝ) ≤ 8 * Real.sqrt (d : ℝ) := Nat.floor_le (by positivity)
  set B := {I : (Ideal (QuadO d))⁰ // (I : Ideal (QuadO d)).absNorm ≤ M}
  have hB_fin : Finite B := (Ideal.finite_setOfPred_absNorm_le₀ (S := QuadO d) M).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  have hB_card : (Nat.card B : ℝ) ≤ 32 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) := by
    have h1 := card_ideals_absNorm_le (S := QuadO d) finrank_quadO M hM_ge1
    have hlogM : Real.log (M : ℝ) + 1 ≤ 4 * (Real.log (d : ℝ) + 1) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hl1 : Real.log (M : ℝ) ≤ Real.log (8 * Real.sqrt (d : ℝ)) :=
        Real.log_le_log hM_pos hM_le
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hd_Rpos).ne',
        Real.log_sqrt hd_Rpos.le] at hl1
      linarith only [hl1, log_eight_lt_three, hlogd_nn]
    calc (Nat.card B : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := h1
      _ ≤ (8 * Real.sqrt (d : ℝ)) * (4 * (Real.log (d : ℝ) + 1)) :=
          mul_le_mul hM_le hlogM (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge1); linarith) (by positivity)
      _ = 32 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) := by ring
  set H := {x : ClassGroup (QuadO d) // x ^ 3 = 1}
  have hH_fin : Finite H := Subtype.finite
  let _ : Fintype H := Fintype.ofFinite H
  -- Helper: given a class c and target log-ratio T, produce an ideal I ∈ B with mk0 I = c and γ ∈ J_c
  let Jof : ClassGroup (QuadO d) → (Ideal (QuadO d))⁰ :=
    fun c => (ClassGroup.mk0_surjective (R := QuadO d) c⁻¹).choose
  have hJof : ∀ c : ClassGroup (QuadO d), ClassGroup.mk0 (Jof c) = c⁻¹ :=
    fun c => (ClassGroup.mk0_surjective (R := QuadO d) c⁻¹).choose_spec
  have hstep : ∀ (c : ClassGroup (QuadO d)) (T : ℝ),
      ∃ (γ : QuadO d) (I : B),
        γ ≠ 0 ∧
        Ideal.span ({γ} : Set (QuadO d)) = (Jof c : Ideal (QuadO d)) * (I.1 : Ideal (QuadO d)) ∧
        ClassGroup.mk0 I.1 = c ∧
        |logRatio hd0 γ - T| ≤ (1 / 4 : ℝ) * Real.log (d : ℝ) + Real.log 8 := by
    intro c T
    have hJne : (Jof c : Ideal (QuadO d)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (Jof c).2
    obtain ⟨γ, hγJ, hγne, hprod, hlog⟩ := pigeonhole_minkowski hd (Jof c : Ideal (QuadO d)) hJne T
    have hdvd : (Jof c : Ideal (QuadO d)) ∣ Ideal.span ({γ} : Set (QuadO d)) :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hγJ)
    obtain ⟨I₀, hI₀_eq⟩ := hdvd
    have hI₀_ne : I₀ ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mul_bot] at hI₀_eq
      exact hγne (Ideal.span_singleton_eq_bot.mp hI₀_eq)
    have hI₀_mem : I₀ ∈ (Ideal (QuadO d))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI₀_ne
    have hI₀_norm : I₀.absNorm ≤ M := by
      refine Nat.le_floor ?_
      have hmul_norm : ((Jof c : Ideal (QuadO d)).absNorm : ℝ) * (I₀.absNorm : ℝ) ≤
          8 * ((Jof c : Ideal (QuadO d)).absNorm : ℝ) * Real.sqrt (d : ℝ) := by
        have h1 : (((Jof c : Ideal (QuadO d)) * I₀).absNorm : ℝ) =
            ((Jof c : Ideal (QuadO d)).absNorm : ℝ) * (I₀.absNorm : ℝ) := by
          rw [map_mul]; push_cast; rfl
        rw [← h1, ← hI₀_eq, absNorm_span_eq_abs_emb_mul hd0 γ]
        exact hprod
      have hJN_pos : (0 : ℝ) < ((Jof c : Ideal (QuadO d)).absNorm : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (Jof c))
      nlinarith only [hmul_norm, hJN_pos]
    have hcls : ClassGroup.mk0 ⟨I₀, hI₀_mem⟩ = c := by
      have hprod_mk : ClassGroup.mk0 (Jof c) * ClassGroup.mk0 ⟨I₀, hI₀_mem⟩ = 1 := by
        rw [← map_mul]
        have hprinc : ((Jof c * ⟨I₀, hI₀_mem⟩ : (Ideal (QuadO d))⁰) : Ideal (QuadO d)).IsPrincipal :=
          ⟨⟨γ, hI₀_eq.symm⟩⟩
        exact (ClassGroup.mk0_eq_one_iff _).mpr hprinc
      rw [hJof c] at hprod_mk
      calc ClassGroup.mk0 ⟨I₀, hI₀_mem⟩
          = c * (c⁻¹ * ClassGroup.mk0 ⟨I₀, hI₀_mem⟩) := by group
        _ = c * 1 := by rw [hprod_mk]
        _ = c := mul_one c
    exact ⟨γ, ⟨⟨I₀, hI₀_mem⟩, hI₀_norm⟩, hγne, hI₀_eq, hcls, hlog⟩
  by_cases hS : S.card = 0
  · -- Empty S case
    rw [hS, max_eq_left (by decide : 0 ≤ 1), Nat.cast_one, mul_one]
    let φ : H → B := fun c => (hstep c.1 0).choose_spec.choose
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ heq
      have h1 := (hstep c₁.1 0).choose_spec.choose_spec.2.2.1
      have h2 := (hstep c₂.1 0).choose_spec.choose_spec.2.2.1
      refine Subtype.ext ?_
      rw [← h1, ← h2]
      exact congrArg (fun b : B => ClassGroup.mk0 b.1) heq
    have hH_le : (Nat.card H : ℝ) ≤ (Nat.card B : ℝ) := by
      exact_mod_cast Nat.card_le_card_of_injective φ hφ_inj
    have hlog1 : (1 : ℝ) ≤ Real.log (d : ℝ) + 1 := by linarith only [hlogd_nn]
    have hsq_ge : Real.log (d : ℝ) + 1 ≤ (Real.log (d : ℝ) + 1) ^ 2 := by nlinarith only [hlog1]
    have h32 : 32 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) ≤
        2000 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
      nlinarith only [hsq_ge, hnn, hlog1]
    exact (hH_le.trans hB_card).trans h32
  · -- Nonempty S case
    have hS_pos : 1 ≤ S.card := by omega
    rw [max_eq_right hS_pos]
    -- Construct split prime ideal for each p ∈ S
    have hS_data : ∀ p : S,
        ∃ P : Ideal (QuadO d),
          P ≠ ⊥ ∧
          P.absNorm = p.1 ∧
          P * P.map (conjO (d := d)).toRingHom = Ideal.span {(p.1 : QuadO d)} ∧
          IsCoprime P (P.map (conjO (d := d)).toRingHom) := by
      intro p
      obtain ⟨hp_below, hp3, hndvd, hsq⟩ := Finset.mem_filter.mp p.2
      exact split_prime_data (Nat.mem_primesBelow.mp hp_below).2 hp3 hndvd hsq
    let Pof : S → Ideal (QuadO d) := fun p => (hS_data p).choose
    have hPof_ne : ∀ p : S, Pof p ≠ ⊥ := fun p => (hS_data p).choose_spec.1
    have hPof_norm : ∀ p : S, (Pof p).absNorm = p.1 := fun p => (hS_data p).choose_spec.2.1
    have hPof_mul : ∀ p : S, Pof p * (Pof p).map (conjO (d := d)).toRingHom = Ideal.span {(p.1 : QuadO d)} :=
      fun p => (hS_data p).choose_spec.2.2.1
    have hPof_cop : ∀ p : S, IsCoprime (Pof p) ((Pof p).map (conjO (d := d)).toRingHom) :=
      fun p => (hS_data p).choose_spec.2.2.2
    let P0of : S → (Ideal (QuadO d))⁰ := fun p => ⟨Pof p, mem_nonZeroDivisors_iff_ne_zero.mpr (hPof_ne p)⟩
    let Pbar0of : S → (Ideal (QuadO d))⁰ := fun p =>
      ⟨(Pof p).map (conjO (d := d)).toRingHom, mem_nonZeroDivisors_iff_ne_zero.mpr (by
        intro hbot
        have := absNorm_map_conjO (Pof p)
        rw [hbot, map_zero, hPof_norm p] at this
        have hp_prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p.2).1).2
        exact hp_prime.ne_zero this.symm)⟩
    have hPbar_inv : ∀ p : S, ClassGroup.mk0 (Pbar0of p) = (ClassGroup.mk0 (P0of p))⁻¹ := by
      intro p
      have hprod : ClassGroup.mk0 (P0of p) * ClassGroup.mk0 (Pbar0of p) = 1 := by
        rw [← map_mul]
        have hprinc : ((P0of p * Pbar0of p : (Ideal (QuadO d))⁰) : Ideal (QuadO d)).IsPrincipal :=
          ⟨⟨(p.1 : QuadO d), hPof_mul p⟩⟩
        exact (ClassGroup.mk0_eq_one_iff _).mpr hprinc
      exact eq_inv_of_mul_eq_one_right hprod
    -- Group S by key p = (mk0 (P0of p)) ^ 3
    let key : S → ClassGroup (QuadO d) := fun p => (ClassGroup.mk0 (P0of p)) ^ 3
    -- Canonical basepoint p0(p) in the same key-class
    let baseOf : S → S := fun p =>
      have hne : (Finset.univ.filter (fun q : S => key q = key p)).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
      let m := ((Finset.univ.filter (fun q : S => key q = key p)).image Subtype.val).min'
        (hne.image Subtype.val)
      have hm_mem := Finset.min'_mem ((Finset.univ.filter (fun q : S => key q = key p)).image Subtype.val)
        (hne.image Subtype.val)
      (Finset.mem_image.mp hm_mem).choose
    have hbase_key : ∀ p : S, key (baseOf p) = key p := by
      intro p
      have hne : (Finset.univ.filter (fun q : S => key q = key p)).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
      have hm_mem := Finset.min'_mem ((Finset.univ.filter (fun q : S => key q = key p)).image Subtype.val)
        (hne.image Subtype.val)
      exact (Finset.mem_filter.mp (Finset.mem_image.mp hm_mem).choose_spec.1).2
    have hbase_eq : ∀ p₁ p₂ : S, key p₁ = key p₂ → baseOf p₁ = baseOf p₂ := by
      intro p₁ p₂ hkey
      dsimp only [baseOf]
      simp_rw [hkey]
    -- For each p ∈ S, P(p)^3 * Pbar(baseOf p)^3 is principal: choose α_p
    have hα_ex : ∀ p : S, ∃ α : QuadO d,
        Ideal.span ({α} : Set (QuadO d)) = Pof p ^ 3 * ((Pof (baseOf p)).map (conjO (d := d)).toRingHom) ^ 3 := by
      intro p
      let I0 : (Ideal (QuadO d))⁰ := P0of p ^ 3 * Pbar0of (baseOf p) ^ 3
      have hmk1 : ClassGroup.mk0 I0 = 1 := by
        dsimp only [I0]
        rw [map_mul, map_pow, map_pow, hPbar_inv (baseOf p), inv_pow]
        change key p * (key (baseOf p))⁻¹ = 1
        rw [hbase_key p, mul_inv_cancel]
      have hprinc := (ClassGroup.mk0_eq_one_iff I0.2).mp hmk1
      obtain ⟨α, hα⟩ := hprinc
      exact ⟨α, hα.symm⟩
    let αOf : S → QuadO d := fun p => (hα_ex p).choose
    have hαOf : ∀ p : S,
        Ideal.span ({αOf p} : Set (QuadO d)) =
          Pof p ^ 3 * ((Pof (baseOf p)).map (conjO (d := d)).toRingHom) ^ 3 :=
      fun p => (hα_ex p).choose_spec
    let tOf : S → ℝ := fun p => logRatio hd0 (αOf p)
    -- Map (c, p) ∈ H × S to cls(c, p) = c * mk0 (P0of (baseOf p)), then to B via hstep
    let clsOf : H × S → ClassGroup (QuadO d) := fun x => x.1.1 * ClassGroup.mk0 (P0of (baseOf x.2))
    let γOf : H × S → QuadO d := fun x => (hstep (clsOf x) (tOf x.2)).choose
    let Φ : H × S → B := fun x => (hstep (clsOf x) (tOf x.2)).choose_spec.choose
    have hΦ_span : ∀ x : H × S,
        Ideal.span ({γOf x} : Set (QuadO d)) = (Jof (clsOf x) : Ideal (QuadO d)) * ((Φ x).1 : Ideal (QuadO d)) :=
      fun x => (hstep (clsOf x) (tOf x.2)).choose_spec.choose_spec.2.1
    have hΦ_cls : ∀ x : H × S, ClassGroup.mk0 (Φ x).1 = clsOf x :=
      fun x => (hstep (clsOf x) (tOf x.2)).choose_spec.choose_spec.2.2.1
    have hΦ_log : ∀ x : H × S,
        |logRatio hd0 (γOf x) - tOf x.2| ≤ (1 / 4 : ℝ) * Real.log (d : ℝ) + Real.log 8 :=
      fun x => (hstep (clsOf x) (tOf x.2)).choose_spec.choose_spec.2.2.2
    have hΦ_γne : ∀ x : H × S, γOf x ≠ 0 :=
      fun x => (hstep (clsOf x) (tOf x.2)).choose_spec.choose_spec.1
    -- Bound every fiber of Φ by 49 * (log d + 1)
    have hfiber_bd : ∀ I₀ : B,
        ((Finset.univ.filter (fun x : H × S => Φ x = I₀)).card : ℝ) ≤ 49 * (Real.log (d : ℝ) + 1) := by
      intro I₀
      set F := Finset.univ.filter (fun x : H × S => Φ x = I₀)
      rcases F.eq_empty_or_nonempty with hEmp | ⟨x₁, hx₁⟩
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hx₁_eq : Φ x₁ = I₀ := (Finset.mem_filter.mp hx₁).2
        have hsame : ∀ x ∈ F, clsOf x = clsOf x₁ ∧ key x.2 = key x₁.2 ∧
            baseOf x.2 = baseOf x₁.2 ∧ x.1 = x₁.1 := by
          intro x hx
          have hx_eq : Φ x = I₀ := (Finset.mem_filter.mp hx).2
          have hcls : clsOf x = clsOf x₁ := by
            rw [← hΦ_cls x, ← hΦ_cls x₁, hx_eq, hx₁_eq]
          have hkey : key x.2 = key x₁.2 := by
            have h3 := congrArg (fun g : ClassGroup (QuadO d) => g ^ 3) hcls
            dsimp only [clsOf] at h3
            rw [mul_pow, mul_pow, x.1.2, x₁.1.2, one_mul, one_mul] at h3
            change key (baseOf x.2) = key (baseOf x₁.2) at h3
            rwa [hbase_key x.2, hbase_key x₁.2] at h3
          have hbase : baseOf x.2 = baseOf x₁.2 := hbase_eq x.2 x₁.2 hkey
          have hc : x.1 = x₁.1 := by
            refine Subtype.ext ?_
            dsimp only [clsOf] at hcls
            rw [hbase] at hcls
            exact mul_right_cancel hcls
          exact ⟨hcls, hkey, hbase, hc⟩
        have hunit_ex : ∀ x : H × S, x ∈ F →
            ∃ u : (QuadO d)ˣ, γOf x = (u : QuadO d) * γOf x₁ := by
          intro x hx
          have hcls := (hsame x hx).1
          have hx_eq : Φ x = I₀ := (Finset.mem_filter.mp hx).2
          have hspan : Ideal.span ({γOf x} : Set (QuadO d)) = Ideal.span ({γOf x₁} : Set (QuadO d)) := by
            rw [hΦ_span x, hΦ_span x₁, hcls, hx_eq, hx₁_eq]
          obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
          refine ⟨u⁻¹, ?_⟩
          have h1 : ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * γOf x₁ =
              ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (γOf x * (u : QuadO d)) :=
            congrArg (fun z => ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * z) hu.symm
          have h2 : ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (γOf x * (u : QuadO d)) = γOf x := by
            calc ((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (γOf x * (u : QuadO d))
                = γOf x * (((u⁻¹ : (QuadO d)ˣ) : QuadO d) * (u : QuadO d)) := by ring
              _ = γOf x * 1 := by rw [Units.inv_mul]
              _ = γOf x := mul_one _
          rw [h2] at h1
          exact h1.symm
        let uOf : H × S → (QuadO d)ˣ := fun x =>
          if hx : x ∈ F then (hunit_ex x hx).choose else 1
        have huOf : ∀ x ∈ F, γOf x = (uOf x : QuadO d) * γOf x₁ := by
          intro x hx
          dsimp only [uOf]
          rw [dif_pos hx]
          exact (hunit_ex x hx).choose_spec
        let f : H × S → ℝ := fun x => tOf x.2 - logRatio hd0 (uOf x : QuadO d)
        set R_rad : ℝ := (1 / 2 : ℝ) * Real.log (d : ℝ) + 2 * Real.log 8
        have hR_nn : 0 ≤ R_rad := by
          have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
          dsimp only [R_rad]
          linarith only [hlogd_nn, this]
        have hf_mem : ∀ x ∈ F, tOf x₁.2 - R_rad ≤ f x ∧ f x ≤ (tOf x₁.2 - R_rad) + 2 * R_rad := by
          intro x hx
          have hlog_u : logRatio hd0 (γOf x) = logRatio hd0 (uOf x : QuadO d) + logRatio hd0 (γOf x₁) := by
            rw [huOf x hx]
            exact logRatio_mul hd0 (uOf x).ne_zero (hΦ_γne x₁)
          have h1 := abs_le.mp (hΦ_log x)
          have h2 := abs_le.mp (hΦ_log x₁)
          dsimp only [f, R_rad]
          constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hlog_u]
        have hf_sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 / 4 : ℝ) < |f x - f y| := by
          intro x hx y hy hxy
          have hpx : x.2 ≠ y.2 := by
            intro hp
            apply hxy
            exact Prod.ext ((hsame x hx).2.2.2.trans (hsame y hy).2.2.2.symm) hp
          have hval_ne : x.2.1 ≠ y.2.1 := fun h => hpx (Subtype.ext h)
          have hbase_xy : baseOf x.2 = baseOf y.2 :=
            (hsame x hx).2.2.1.trans (hsame y hy).2.2.1.symm
          set p₀ := baseOf x.2
          have hp₀_pr : p₀.1.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p₀.2).1).2
          have hp₁_pr : x.2.1.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp x.2.2).1).2
          have hp₂_pr : y.2.1.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp y.2.2).1).2
          have hp₁_lt : (x.2.1 : ℝ) < ((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ) := by
            have hltZ : x.2.1 < Z := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp x.2.2).1).1
            have h1 : (x.2.1 : ℝ) < (Z : ℝ) := by exact_mod_cast hltZ
            have h2 : (Z : ℝ) ≤ ((d : ℝ) / 8) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
            rw [hd_abs]
            linarith only [h1, h2]
          have hp₂_lt : (y.2.1 : ℝ) < ((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ) := by
            have hltZ : y.2.1 < Z := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp y.2.2).1).1
            have h1 : (y.2.1 : ℝ) < (Z : ℝ) := by exact_mod_cast hltZ
            have h2 : (Z : ℝ) ≤ ((d : ℝ) / 8) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
            rw [hd_abs]
            linarith only [h1, h2]
          have hα₂' : Ideal.span ({αOf y.2} : Set (QuadO d)) =
              Pof y.2 ^ 3 * ((Pof p₀).map (conjO (d := d)).toRingHom) ^ 3 := by
            rw [hbase_xy]; exact hαOf y.2
          have hsep := ev_separation hd_sq hd hp₀_pr hp₁_pr hp₂_pr hval_ne hp₁_lt hp₂_lt
            (hPof_mul p₀) (hPof_norm x.2) (hPof_mul x.2) (hPof_cop x.2)
            (hPof_norm y.2) (hPof_mul y.2) (hαOf x.2) hα₂' (uOf x * (uOf y)⁻¹)
          have hlog_ratio_u : logRatio hd0 ((uOf x * (uOf y)⁻¹ : (QuadO d)ˣ) : QuadO d) =
              logRatio hd0 (uOf x : QuadO d) - logRatio hd0 (uOf y : QuadO d) := by
            rw [Units.val_mul, logRatio_mul hd0 (uOf x).ne_zero (uOf y)⁻¹.ne_zero, logRatio_unit_inv]
            ring
          have hdiff : f x - f y =
              (logRatio hd0 (αOf x.2) - logRatio hd0 (αOf y.2)) -
                logRatio hd0 ((uOf x * (uOf y)⁻¹ : (QuadO d)ˣ) : QuadO d) := by
            dsimp only [f, tOf]
            rw [hlog_ratio_u]
            ring
          rwa [hdiff]
        have hcard := card_le_of_separated_in_Icc F f (tOf x₁.2 - R_rad) (2 * R_rad) (1 / 4)
          (by norm_num) (by linarith only [hR_nn]) hf_mem hf_sep
        have hbd : 2 * R_rad / (1 / 4 : ℝ) + 1 ≤ 49 * (Real.log (d : ℝ) + 1) := by
          dsimp only [R_rad]
          linarith only [log_eight_lt_three, hlogd_nn]
        exact hcard.trans hbd
    -- Sum fiber sizes over B
    have hpart : Fintype.card (H × S) = ∑ I₀ : B, (Finset.univ.filter (fun x : H × S => Φ x = I₀)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.univ) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (Φ x))
    have hprod_card : (Nat.card H : ℝ) * (S.card : ℝ) = (Fintype.card (H × S) : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe]
      push_cast
      rfl
    have hsum_le : (Fintype.card (H × S) : ℝ) ≤ (Nat.card B : ℝ) * (49 * (Real.log (d : ℝ) + 1)) := by
      rw [hpart, Nat.cast_sum]
      calc ∑ I₀ : B, ((Finset.univ.filter (fun x : H × S => Φ x = I₀)).card : ℝ)
          ≤ ∑ _I₀ : B, (49 * (Real.log (d : ℝ) + 1)) := Finset.sum_le_sum fun I₀ _ => hfiber_bd I₀
        _ = (Fintype.card B : ℝ) * (49 * (Real.log (d : ℝ) + 1)) := by simp
        _ = (Nat.card B : ℝ) * (49 * (Real.log (d : ℝ) + 1)) := by rw [Nat.card_eq_fintype_card]
    rw [hprod_card]
    calc (Fintype.card (H × S) : ℝ)
        ≤ (Nat.card B : ℝ) * (49 * (Real.log (d : ℝ) + 1)) := hsum_le
      _ ≤ (32 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1)) * (49 * (Real.log (d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hB_card (by linarith only [hlogd_nn])
      _ = 1568 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) ^ 2 := by ring
      _ ≤ 2000 * Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) ^ 2 := by
          have : 0 ≤ Real.sqrt (d : ℝ) * (Real.log (d : ℝ) + 1) ^ 2 := by positivity
          nlinarith only [this]

end FixedD

theorem H3_full :
    ∃ C : ℝ, ∀ d : ℤ, Squarefree d → 1 < d →
      ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
        else 1 : ℕ) : ℝ) *
      ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).filter
        (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
      C * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) ^ 2 := by
  refine ⟨2000, fun d hd_sq hd_gt => ?_⟩
  have hirr : Irreducible (quadPoly d) := quadPoly_irreducible hd_sq hd_gt
  rw [dif_pos hirr]
  let _ : Fact (Irreducible (quadPoly d)) := ⟨hirr⟩
  exact h3_fixed_d hd_sq hd_gt

end QuadraticField

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1.H3 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H3.H3_full
