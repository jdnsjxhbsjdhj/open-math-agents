import OMAStatements.S_mo_167441
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_167441

variable {R : Type} [CommRing R]

lemma hasSubst2 {f g : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) :
    MvPowerSeries.HasSubst (![f, g] : Fin 2 → MvPowerSeries Unit R) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  fin_cases s
  · exact hf
  · exact hg

lemma const_zero (F : FormalGroup R) (n : ℕ) :
    PowerSeries.constantCoeff (nSeries F n) = 0 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries]
    refine MvPowerSeries.constantCoeff_subst_eq_zero
      (hasSubst2 ih PowerSeries.constantCoeff_X) ?_ F.zero_constantCoeff
    intro s
    fin_cases s
    · exact ih
    · exact PowerSeries.constantCoeff_X

lemma coeff_one_subst (F : FormalGroup R) {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (MvPowerSeries.subst ![f, g] F.toPowerSeries : PowerSeries R) =
      PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
  have h := MvPowerSeries.coeff_subst (hasSubst2 hf hg) F.toPowerSeries (Finsupp.single () 1)
  refine Eq.trans h ?_
  have key : ∀ d : Fin 2 →₀ ℕ,
      (MvPowerSeries.coeff (Finsupp.single () 1)
        (d.prod fun s e => ((![f, g] : Fin 2 → MvPowerSeries Unit R) s) ^ e) : R) =
      PowerSeries.coeff 1 (f ^ d 0 * g ^ d 1) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rfl
  simp only [key]
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  rw [finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 1 1}),
    Finset.sum_pair hne]
  · simp [F.lin_coeff_X, F.lin_coeff_Y]
  · intro d hd
    by_contra hd'
    apply hd
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hd'
    show _ • _ = _
    by_cases h2 : 2 ≤ d 0 + d 1
    · have : (PowerSeries.X : PowerSeries R) ^ (d 0 + d 1) ∣ f ^ d 0 * g ^ d 1 := by
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hf) _)
          (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hg) _)
      rw [PowerSeries.X_pow_dvd_iff.1 this 1 (by omega), smul_zero]
    · have : d = 0 := by
        by_contra h0
        have h3 : ¬ (d 0 = 0 ∧ d 1 = 0) := fun h => h0 (by
          ext i; fin_cases i
          · exact h.1
          · exact h.2)
        have h4 : ¬ (d 0 = 1 ∧ d 1 = 0) := fun h => hd'.1 (by
          ext i; fin_cases i
          · simpa using h.1
          · simpa using h.2)
        have h5 : ¬ (d 0 = 0 ∧ d 1 = 1) := fun h => hd'.2 (by
          ext i; fin_cases i
          · simpa using h.1
          · simpa using h.2)
        omega
      subst this
      have h0 : MvPowerSeries.coeff 0 F.toPowerSeries = 0 := F.zero_constantCoeff
      rw [h0, zero_smul]

lemma coeff_one (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff 1 (nSeries F n) = (n : R) := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries, coeff_one_subst F (const_zero F n) PowerSeries.constantCoeff_X, ih]
    simp

lemma u_zero (F : FormalGroup R) (p : ℕ) : u F p 0 = (p : R) := by
  rw [u, pow_zero, coeff_one]

lemma nSeries_map {S : Type} [CommRing S] (φ : R →+* S) (F : FormalGroup R) (n : ℕ) :
    nSeries (F.map φ) n = PowerSeries.map φ (nSeries F n) := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries, nSeries, ih]
    refine Eq.trans ?_ (MvPowerSeries.map_subst
      (hasSubst2 (const_zero F n) PowerSeries.constantCoeff_X) F.toPowerSeries).symm
    rw [FormalGroup.map_toPowerSeries]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (PowerSeries.map_X φ).symm

lemma u_map {S : Type} [CommRing S] (φ : R →+* S) (F : FormalGroup R) (p i : ℕ) :
    u (F.map φ) p i = φ (u F p i) := by
  rw [u, u, nSeries_map, PowerSeries.coeff_map]

lemma I_zero (F : FormalGroup R) (p : ℕ) : I F p 0 = ⊥ := by
  simp [I]

lemma I_mono (F : FormalGroup R) (p : ℕ) {i j : ℕ} (h : i ≤ j) : I F p i ≤ I F p j := by
  apply Ideal.span_mono
  rintro r ⟨k, hk, rfl⟩
  exact ⟨k, by omega, rfl⟩

lemma I_succ (F : FormalGroup R) (p i : ℕ) :
    I F p (i + 1) = Ideal.span {u F p i} ⊔ I F p i := by
  rw [I, I, ← Ideal.span_union]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact Or.inr ⟨j, h, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩

lemma crit (F : FormalGroup R) (p h : ℕ) (hr : ∀ i < h, RegularAt F p i)
    (ht : I F p (h + 1) = ⊤) (i : ℕ) : RegularAt F p i := by
  rcases lt_trichotomy i h with hi | rfl | hi
  · exact hr i hi
  · intro x hx
    have h1 : (1 : R) ∈ I F p (i + 1) := ht ▸ Submodule.mem_top
    rw [I_succ, Ideal.mem_span_singleton_sup] at h1
    obtain ⟨a, b, hb, hab⟩ := h1
    have : x = a * (u F p i * x) + x * b := by linear_combination (-x) * hab
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hb)
  · intro x _
    exact I_mono F p (show h + 1 ≤ i by omega) (ht ▸ Submodule.mem_top)

lemma crit_unit (F : FormalGroup R) (p : ℕ) (hp : IsUnit (p : R)) (i : ℕ) :
    RegularAt F p i := by
  refine crit F p 0 (by simp) ?_ i
  rw [I_succ, u_zero, Ideal.span_singleton_eq_top.2 hp, top_sup_eq]

lemma I_one (F : FormalGroup R) (p : ℕ) : I F p 1 = Ideal.span {(p : R)} := by
  rw [I_succ, I_zero, sup_bot_eq, u_zero]

lemma witt (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (F : FormalGroup (WittVector p k)) :
    LandweberExact F ↔
      u (F.map (WittVector.constantCoeff : WittVector p k →+* k)) p 1 ≠ 0 := by
  have hk : ∀ x : WittVector p k, x ∈ I F p 1 ↔ WittVector.constantCoeff x = 0 := by
    intro x
    rw [I_one, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
  rw [u_map]
  constructor
  · intro H h0
    have := H p Fact.out 1 1 (by rw [mul_one, hk]; exact h0)
    rw [hk, map_one] at this
    exact one_ne_zero this
  · intro h0 q hq i
    by_cases hqp : q = p
    · subst hqp
      refine crit F q 1 ?_ ?_ i
      · intro j hj
        obtain rfl : j = 0 := by omega
        intro x hx
        rw [I_zero, Ideal.mem_bot, u_zero] at *
        exact (mul_eq_zero.1 hx).resolve_left (WittVector.p_nonzero q k)
      · rw [I_succ, Ideal.span_singleton_eq_top.2, top_sup_eq]
        exact WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    · apply crit_unit
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change WittVector.constantCoeff (q : WittVector p k) ≠ 0
      rw [map_natCast, Ne, CharP.cast_eq_zero_iff k p]
      exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h).symm

lemma nSeries_mul (n : ℕ) :
    nSeries (FormalGroup.𝔾ₘ : FormalGroup R) n = (1 + PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have hs := hasSubst2 (const_zero (FormalGroup.𝔾ₘ : FormalGroup R) n)
      PowerSeries.constantCoeff_X
    rw [nSeries, FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs]
    change nSeries _ n + PowerSeries.X + nSeries _ n * PowerSeries.X = _
    rw [ih]
    ring

lemma nSeries_add (n : ℕ) :
    nSeries (FormalGroup.𝔾ₐ : FormalGroup R) n = n • PowerSeries.X := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have hs := hasSubst2 (const_zero (FormalGroup.𝔾ₐ : FormalGroup R) n)
      PowerSeries.constantCoeff_X
    rw [nSeries, FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    change nSeries _ n + PowerSeries.X = _
    rw [ih, succ_nsmul]

lemma u_mul (p : ℕ) (hp : p.Prime) : u (FormalGroup.𝔾ₘ : FormalGroup R) p 1 = 1 := by
  rw [u, nSeries_mul, pow_one, map_sub, PowerSeries.coeff_one, if_neg hp.ne_zero, sub_zero]
  have : ((1 + PowerSeries.X : PowerSeries R)) ^ p =
      (((1 + Polynomial.X : Polynomial R) ^ p : Polynomial R) : PowerSeries R) := by
    simp
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one]

lemma u_add (p : ℕ) (hp : p.Prime) : u (FormalGroup.𝔾ₐ : FormalGroup R) p 1 = 0 := by
  rw [u, nSeries_add, pow_one, map_nsmul, PowerSeries.coeff_X, if_neg hp.one_lt.ne', smul_zero]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_167441.main := by
  refine ⟨fun R _ F n => coeff_one F n, ?_, ?_, ?_⟩
  · intro R _ _ F p hp i
    apply crit_unit
    have h : IsUnit (algebraMap ℚ R (p : ℚ)) :=
      (IsUnit.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero)).map _
    rwa [map_natCast] at h
  · intro R _ F H p hp i
    obtain ⟨h, h1, h2⟩ := H p hp
    exact crit F p h h1 h2 i
  · intro p _ k _ _ _
    refine ⟨witt p k, ?_, ?_⟩
    · rw [witt, u_map, u_mul p Fact.out, map_one]
      exact one_ne_zero
    · rw [witt, u_map, u_add p Fact.out, map_zero]
      exact fun h => h rfl
