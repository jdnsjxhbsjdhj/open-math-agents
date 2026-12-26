import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
Proof of `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H4`:
Deligne-Serre lifting lemma modulo `1 + √(-2)` over `ℤ[√(-2)]` for commuting `ℤ[√(-2)]`-integral
operators on a finite-dimensional `ℂ`-vector space.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H4

open scoped Classical

/-! ## Section 1: Pure Commutative Algebra Lifting for Finite-Dimensional `ℂ`-Algebras -/

section CommAlg

private lemma charP_three_of_field {F : Type*} [Field F] (h3 : ((3 : ℕ) : F) = 0) :
    CharP F 3 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hmod : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hr : ((n % 3 : ℕ) : F) = 0 := by
      have hcast : (n : F) = ((3 : ℕ) : F) * ((n / 3 : ℕ) : F) + ((n % 3 : ℕ) : F) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ← hmod]
      rw [h3, zero_mul, zero_add] at hcast
      exact hcast.symm.trans hn
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hr0 : n % 3 = 0 := by
      interval_cases h : n % 3
      · rfl
      · exfalso
        rw [Nat.cast_one] at hr
        exact one_ne_zero hr
      · exfalso
        have h21 : ((2 : ℕ) : F) * ((2 : ℕ) : F) = (1 : F) := by
          have h4 : ((4 : ℕ) : F) = ((3 : ℕ) : F) + 1 := by norm_num
          have h22 : ((2 : ℕ) : F) * ((2 : ℕ) : F) = ((4 : ℕ) : F) := by norm_num
          rw [h22, h4, h3, zero_add]
        rw [hr, zero_mul] at h21
        exact zero_ne_one h21
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, h3, zero_mul]

variable {B : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]

private lemma isMaximal_of_isPrime_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsPrime) : 𝔮.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  haveI : IsDomain (B ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨exists_pair_ne (B ⧸ 𝔮), mul_comm, fun {x} hx => ?_⟩
  let L : (B ⧸ 𝔮) →ₗ[ℂ] (B ⧸ 𝔮) := LinearMap.mulLeft ℂ x
  have hinj : Function.Injective L := fun a b hab =>
    mul_left_cancel₀ hx (by simpa [L] using hab)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj 1
  exact ⟨y, by simpa [L, mul_comm] using hy⟩

private lemma finite_maximalIdeals_fd : Set.Finite { 𝔮 : Ideal B | 𝔮.IsMaximal } := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ B + 1)
  have hcop : Pairwise fun i j : s => IsCoprime i.1 j.1 := by
    intro i j hij
    have hi : i.1.IsMaximal := hs_sub i.2
    have hj : j.1.IsMaximal := hs_sub j.2
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact Ideal.isCoprime_iff_sup_eq.mpr (hi.coprime_of_ne hj hne)
  let e := Ideal.quotientInfRingEquivPiQuotient (fun i : s => i.1) hcop
  let f : B →ₗ[ℂ] ∀ i : s, B ⧸ i.1 := {
    toFun := fun b i => Ideal.Quotient.mk i.1 b
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun c b => by
      ext i
      exact map_smul (Ideal.Quotient.mkₐ ℂ i.1) c b }
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨b, ?_⟩
    ext i
    exact congrFun hq i
  have hle : Module.finrank ℂ (∀ i : s, B ⧸ i.1) ≤ Module.finrank ℂ B :=
    LinearMap.finrank_le_finrank_of_surjective hf_surj
  have hpi : Module.finrank ℂ (∀ i : s, B ⧸ i.1) = ∑ i : s, Module.finrank ℂ (B ⧸ i.1) :=
    Module.finrank_pi_fintype ℂ
  have hge : s.card ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
        apply Finset.sum_le_sum
        intro i _
        haveI : i.1.IsMaximal := hs_sub i.2
        letI : Field (B ⧸ i.1) := Ideal.Quotient.field i.1
        exact Module.finrank_pos
  omega

private lemma exists_finset_maximalIdeals_prod_pow_eq_bot [Nontrivial B] :
    ∃ (Ms : Finset (Ideal B)) (N : ℕ), 0 < N ∧
      (∀ 𝔮 ∈ Ms, 𝔮.IsMaximal) ∧ (∏ 𝔮 ∈ Ms, 𝔮) ^ N = ⊥ := by
  let Ms : Finset (Ideal B) := finite_maximalIdeals_fd (B := B).toFinset
  have hMs : ∀ 𝔮 ∈ Ms, 𝔮.IsMaximal := fun 𝔮 h𝔮 =>
    (Set.Finite.mem_toFinset _).mp h𝔮
  let J : Ideal B := ∏ 𝔮 ∈ Ms, 𝔮
  have hJ_le_rad : J ≤ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    have hPmax : P.IsMaximal := isMaximal_of_isPrime_fd hP.2
    have hPmem : P ∈ Ms := (Set.Finite.mem_toFinset _).mpr hPmax
    exact Ideal.prod_le_inf.trans (Finset.inf_le hPmem)
  haveI : IsNoetherianRing B := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad (IsNoetherian.noetherian J)
  refine ⟨Ms, n + 1, Nat.succ_pos n, hMs, ?_⟩
  rw [eq_bot_iff]
  exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn

private lemma algHom_of_isMaximal_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsMaximal) :
    ∃ χ : B →ₐ[ℂ] ℂ, RingHom.ker χ.toRingHom = 𝔮 := by
  haveI : 𝔮.IsMaximal := h𝔮
  letI : Field (B ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral ℂ (B ⧸ 𝔮) := Algebra.IsIntegral.of_finite ℂ (B ⧸ 𝔮)
  have hbij : Function.Bijective (Algebra.ofId ℂ (B ⧸ 𝔮)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ 𝔮)
  let e : ℂ ≃ₐ[ℂ] (B ⧸ 𝔮) := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ 𝔮)) hbij
  let χ : B →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔮)
  refine ⟨χ, ?_⟩
  ext b
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, χ]
  constructor
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := by
      have := congrArg e hb
      simpa using this
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    simp [h0]

private lemma ideal_comap_mul_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (I₁ I₂ : Ideal C) : I₁.comap f * I₂.comap f ≤ (I₁ * I₂).comap f := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul ha hb

private lemma ideal_pow_mono {A : Type*} [CommRing A] {I₁ I₂ : Ideal A}
    (hle : I₁ ≤ I₂) (k : ℕ) : I₁ ^ k ≤ I₂ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih hle

private lemma ideal_prod_comap_le {A C ι : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (s : Finset ι) (F : ι → Ideal C) :
    ∏ i ∈ s, (F i).comap f ≤ (∏ i ∈ s, F i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (Ideal.mul_mono le_rfl ih).trans (ideal_comap_mul_le f _ _)

private lemma ideal_pow_comap_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (J : Ideal C) (k : ℕ) : (J.comap f) ^ k ≤ (J ^ k).comap f := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (ideal_comap_mul_le f _ _)

private lemma ideal_le_of_pow_le_prime {A : Type*} [CommRing A] {P J : Ideal A}
    (hP : P.IsPrime) {k : ℕ} (hk : J ^ k ≤ P) : J ≤ P := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hk
    exact absurd (top_le_iff.mp hk) hP.ne_top
  | succ n ih =>
    rw [pow_succ] at hk
    rcases hP.mul_le.mp hk with h1 | h2
    · exact ih h1
    · exact h2

private lemma exists_mem_le_of_prod_le_prime {A ι : Type*} [CommRing A] {P : Ideal A}
    (hP : P.IsPrime) (s : Finset ι) (F : ι → Ideal A) (hprod : ∏ i ∈ s, F i ≤ P) :
    ∃ i ∈ s, F i ≤ P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hprod
    exact absurd (top_le_iff.mp hprod) hP.ne_top
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hprod
    rcases hP.mul_le.mp hprod with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hle⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hle⟩

private lemma lift_prime_to_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial B] (eval : B →ₐ[ℂ] Module.End ℂ V) (heval_inj : Function.Injective eval)
    (𝕋 : Subring B) (𝔭₀ : Ideal 𝕋) (h𝔭₀ : 𝔭₀.IsPrime) :
    ∃ (g : V) (χ : B →ₐ[ℂ] ℂ),
      g ≠ 0 ∧
      (∀ T : B, eval T g = χ T • g) ∧
      (∀ T : 𝕋, χ T.1 = 0 → T ∈ 𝔭₀) := by
  obtain ⟨Ms, N, hN_pos, hMs_max, hMs_pow⟩ :=
    exists_finset_maximalIdeals_prod_pow_eq_bot (B := B)
  have hprod_le : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ 𝔭₀ := by
    have h1 : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ ((∏ 𝔮 ∈ Ms, 𝔮) ^ N).comap 𝕋.subtype :=
      (ideal_pow_mono (ideal_prod_comap_le 𝕋.subtype Ms id) N).trans
        (ideal_pow_comap_le 𝕋.subtype _ N)
    rw [hMs_pow] at h1
    have hbot : (⊥ : Ideal B).comap 𝕋.subtype = ⊥ := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hbot] at h1
    exact h1.trans bot_le
  have hprod_le' : ∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype ≤ 𝔭₀ :=
    ideal_le_of_pow_le_prime h𝔭₀ hprod_le
  obtain ⟨𝔮, h𝔮_mem, h𝔮_le⟩ :=
    exists_mem_le_of_prod_le_prime h𝔭₀ Ms (fun 𝔮 => 𝔮.comap 𝕋.subtype) hprod_le'
  have h𝔮_max : 𝔮.IsMaximal := hMs_max 𝔮 h𝔮_mem
  obtain ⟨χ, hχ_ker⟩ := algHom_of_isMaximal_fd h𝔮_max
  let J : Ideal B := ∏ 𝔮' ∈ Ms.erase 𝔮, 𝔮' ^ N
  have h𝔮J_bot : 𝔮 ^ N * J = ⊥ := by
    have h1 : 𝔮 ^ N * J = ∏ 𝔮' ∈ Ms, 𝔮' ^ N :=
      Finset.mul_prod_erase Ms (fun 𝔮' => 𝔮' ^ N) h𝔮_mem
    have h2 : ∏ 𝔮' ∈ Ms, 𝔮' ^ N = (∏ 𝔮' ∈ Ms, 𝔮') ^ N :=
      Finset.prod_pow Ms N (fun 𝔮' => 𝔮')
    rw [h1, h2, hMs_pow]
  have h𝔮J_cop : IsCoprime (𝔮 ^ N) J := by
    apply IsCoprime.prod_right
    intro 𝔮' h𝔮'
    have hne : 𝔮 ≠ 𝔮' := (Finset.mem_erase.mp h𝔮').1.symm
    have h𝔮'_max : 𝔮'.IsMaximal := hMs_max 𝔮' (Finset.mem_erase.mp h𝔮').2
    exact (Ideal.isCoprime_iff_sup_eq.mpr (h𝔮_max.coprime_of_ne h𝔮'_max hne)).pow
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have htop : 𝔮 ^ N = ⊤ := by
      have := Ideal.isCoprime_iff_sup_eq.mp h𝔮J_cop
      rwa [hbot, sup_bot_eq] at this
    have hle : 𝔮 ^ N ≤ 𝔮 := Ideal.pow_le_self hN_pos.ne'
    rw [htop] at hle
    exact h𝔮_max.ne_top (top_le_iff.mp hle)
  obtain ⟨e, heJ, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne_bot
  have he1_ne : eval e ≠ 0 := fun h0 => he_ne (heval_inj (h0.trans (map_zero eval).symm))
  have hex_v0 : ∃ v₀ : V, eval e v₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact he1_ne (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hex_kill : ∃ k : ℕ, ∀ T ∈ 𝔮 ^ k, eval T (eval e v₀) = 0 := by
    refine ⟨N, fun T hT => ?_⟩
    have hTe : T * e ∈ 𝔮 ^ N * J := Ideal.mul_mem_mul hT heJ
    rw [h𝔮J_bot, Ideal.mem_bot] at hTe
    have : eval T (eval e v₀) = eval (T * e) v₀ := by rw [map_mul]; rfl
    rw [this, hTe, map_zero, LinearMap.zero_apply]
  let k₀ : ℕ := Nat.find hex_kill
  have hk₀_spec : ∀ T ∈ 𝔮 ^ k₀, eval T (eval e v₀) = 0 := Nat.find_spec hex_kill
  have hk₀_ne_zero : k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀_spec 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
    rw [map_one] at h1
    exact hv₀ h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne_zero
  have hm_not : ¬ ∀ T ∈ 𝔮 ^ m, eval T (eval e v₀) = 0 :=
    Nat.find_min hex_kill (by omega)
  push_neg at hm_not
  obtain ⟨T₀, hT₀_mem, hg_ne⟩ := hm_not
  let g : V := eval T₀ (eval e v₀)
  have hg_kill : ∀ S ∈ 𝔮, eval S g = 0 := by
    intro S hS
    have hST₀ : S * T₀ ∈ 𝔮 ^ k₀ := by
      rw [hm, pow_succ']
      exact Ideal.mul_mem_mul hS hT₀_mem
    have : eval S g = eval (S * T₀) (eval e v₀) := by rw [map_mul]; rfl
    rw [this]
    exact hk₀_spec (S * T₀) hST₀
  have hg_eig : ∀ T : B, eval T g = χ T • g := by
    intro T
    have hmem : T - algebraMap ℂ B (χ T) ∈ 𝔮 := by
      rw [← hχ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, AlgHom.commutes]
      simp
    have h0 := hg_kill _ hmem
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply] at h0
    exact sub_eq_zero.mp h0
  refine ⟨g, χ, hg_ne, hg_eig, fun T hT => ?_⟩
  apply h𝔮_le
  rw [Ideal.mem_comap, ← hχ_ker, RingHom.mem_ker]
  exact hT

private lemma lift_maximal_to_zmod3 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial B] (eval : B →ₐ[ℂ] Module.End ℂ V) (heval_inj : Function.Injective eval)
    (𝕋 : Subring B) (𝔪 : Ideal 𝕋) (h𝔪 : 𝔪.IsMaximal) (h3 : (3 : 𝕋) ∈ 𝔪)
    (P₀ : Set ℕ) (gen : ∀ p ∈ P₀, 𝕋) (ev : ℕ → ZMod 3)
    (hgen_mod : ∀ p (hp : p ∈ P₀), gen p hp - ((ev p).val : 𝕋) ∈ 𝔪) :
    ∃ (g : V) (χ : B →ₐ[ℂ] ℂ),
      g ≠ 0 ∧
      (∀ T : B, eval T g = χ T • g) ∧
      ∃ φ : Subring.closure { z : ℂ | ∃ (p : ℕ) (hp : p ∈ P₀), z = χ (gen p hp).1 } →+* ZMod 3,
        ∀ p (hp : p ∈ P₀),
          φ ⟨χ (gen p hp).1, Subring.subset_closure ⟨p, hp, rfl⟩⟩ = ev p := by
  haveI : 𝔪.IsMaximal := h𝔪
  letI : Field (𝕋 ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have h3_zero : ((3 : ℕ) : 𝕋 ⧸ 𝔪) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔪)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  haveI : CharP (𝕋 ⧸ 𝔪) 3 := charP_three_of_field h3_zero
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let q : 𝕋 →+* (𝕋 ⧸ 𝔪) := Ideal.Quotient.mk 𝔪
  let inc : ZMod 3 →+* (𝕋 ⧸ 𝔪) := ZMod.castHom (dvd_refl 3) (𝕋 ⧸ 𝔪)
  have hinc_inj : Function.Injective inc := inc.injective
  obtain ⟨g, χ, hg_ne, hg_eig, hχ_ker_le⟩ :=
    lift_prime_to_eigenvector (B := B) eval heval_inj 𝕋 𝔪 h𝔪.isPrime
  let eval_c : 𝕋 →+* ℂ := χ.toRingHom.comp 𝕋.subtype
  let GoodC : Subring ℂ := {
    carrier := { z : ℂ | ∃ (t : 𝕋) (r : ZMod 3), eval_c t = z ∧ q t = inc r }
    zero_mem' := ⟨0, 0, map_zero _, by simp⟩
    one_mem' := ⟨1, 1, map_one _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨t₁, r₁, rfl, h₁⟩ ⟨t₂, r₂, rfl, h₂⟩
      exact ⟨t₁ + t₂, r₁ + r₂, map_add _ _ _, by rw [map_add, map_add, h₁, h₂]⟩
    neg_mem' := by
      rintro _ ⟨t, r, rfl, h⟩
      exact ⟨-t, -r, map_neg _ _, by rw [map_neg, map_neg, h]⟩
    mul_mem' := by
      rintro _ _ ⟨t₁, r₁, rfl, h₁⟩ ⟨t₂, r₂, rfl, h₂⟩
      exact ⟨t₁ * t₂, r₁ * r₂, map_mul _ _ _, by rw [map_mul, map_mul, h₁, h₂]⟩ }
  let S_c : Subring ℂ :=
    Subring.closure { z : ℂ | ∃ (p : ℕ) (hp : p ∈ P₀), z = χ (gen p hp).1 }
  have hgen_q : ∀ p (hp : p ∈ P₀), q (gen p hp) = inc (ev p) := by
    intro p hp
    have hq_eq : q (gen p hp) = q ((ev p).val : 𝕋) := sub_eq_zero.mp <| by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hgen_mod p hp)
    rw [hq_eq, map_natCast]
    have hinc_val : inc (ev p) = (((ev p).val : ℕ) : 𝕋 ⧸ 𝔪) := by
      have hv : (((ev p).val : ℕ) : ZMod 3) = ev p := ZMod.natCast_zmod_val (ev p)
      conv_lhs => rw [← hv]
      exact map_natCast inc (ev p).val
    exact hinc_val.symm
  have hSc_le : S_c ≤ GoodC := by
    rw [Subring.closure_le]
    rintro z ⟨p, hp, rfl⟩
    exact ⟨gen p hp, ev p, rfl, hgen_q p hp⟩
  have huniq : ∀ (t₁ t₂ : 𝕋) (r₁ r₂ : ZMod 3),
      eval_c t₁ = eval_c t₂ → q t₁ = inc r₁ → q t₂ = inc r₂ → r₁ = r₂ := by
    intro t₁ t₂ r₁ r₂ hev h₁ h₂
    have h0 : χ (t₁ - t₂).1 = 0 := by
      change eval_c (t₁ - t₂) = 0
      rw [map_sub, hev, sub_self]
    have hmem : t₁ - t₂ ∈ 𝔪 := hχ_ker_le (t₁ - t₂) h0
    have hqeq : q t₁ = q t₂ := sub_eq_zero.mp <| by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hinc_inj (h₁.symm.trans (hqeq.trans h₂))
  let φ_fun : S_c → ZMod 3 := fun z => (hSc_le z.2).choose_spec.choose
  have hφ_spec : ∀ (z : S_c) (t : 𝕋) (r : ZMod 3),
      eval_c t = z.1 → q t = inc r → φ_fun z = r := by
    intro z t r ht hr
    obtain ⟨ht0, hr0⟩ := (hSc_le z.2).choose_spec.choose_spec
    exact huniq _ t _ r (ht0.trans ht.symm) hr0 hr
  let φ : S_c →+* ZMod 3 := {
    toFun := φ_fun
    map_one' := hφ_spec 1 1 1 (map_one _) (by simp)
    map_zero' := hφ_spec 0 0 0 (map_zero _) (by simp)
    map_add' := fun z₁ z₂ => by
      obtain ⟨ht₁, hr₁⟩ := (hSc_le z₁.2).choose_spec.choose_spec
      obtain ⟨ht₂, hr₂⟩ := (hSc_le z₂.2).choose_spec.choose_spec
      exact hφ_spec (z₁ + z₂)
        ((hSc_le z₁.2).choose + (hSc_le z₂.2).choose)
        (φ_fun z₁ + φ_fun z₂)
        (by rw [map_add, ht₁, ht₂]; rfl)
        (by rw [map_add, map_add, hr₁, hr₂])
    map_mul' := fun z₁ z₂ => by
      obtain ⟨ht₁, hr₁⟩ := (hSc_le z₁.2).choose_spec.choose_spec
      obtain ⟨ht₂, hr₂⟩ := (hSc_le z₂.2).choose_spec.choose_spec
      exact hφ_spec (z₁ * z₂)
        ((hSc_le z₁.2).choose * (hSc_le z₂.2).choose)
        (φ_fun z₁ * φ_fun z₂)
        (by rw [map_mul, ht₁, ht₂]; rfl)
        (by rw [map_mul, map_mul, hr₁, hr₂]) }
  refine ⟨g, χ, hg_ne, hg_eig, φ, fun p hp => ?_⟩
  exact hφ_spec ⟨χ (gen p hp).1, Subring.subset_closure ⟨p, hp, rfl⟩⟩ (gen p hp) (ev p) rfl
    (hgen_q p hp)

end CommAlg

/-! ## Section 2: `ℤ[√(-2)]` Arithmetic and Main Proof -/

private noncomputable def ω : ℂ := Complex.I * Real.sqrt 2
private noncomputable def ϖ : ℂ := 1 + ω

private lemma ω_sq : ω ^ 2 = -2 := by
  unfold ω
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma ϖ_ne_zero : ϖ ≠ 0 := by
  intro h0
  have h3 : (3 : ℂ) = 0 := by
    have hmul : ϖ * (1 - ω) = 3 := by
      unfold ϖ
      linear_combination -ω_sq
    rw [h0, zero_mul] at hmul
    exact hmul.symm
  norm_num at h3

private lemma zsqrt2_eq_iff {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * ω = (a₂ : ℂ) + (b₂ : ℂ) * ω) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ω, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero,
    Complex.add_im, Complex.intCast_im, Complex.mul_im, one_mul, zero_add] at hre him
  have ha : a₁ = a₂ := by exact_mod_cast hre
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbR : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ hsqrt him
  have hb : b₁ = b₂ := by exact_mod_cast hbR
  exact ⟨ha, hb⟩

private lemma natCast_end_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (v : V) :
    ((n : Module.End ℂ V) v) = (n : ℂ) • v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, LinearMap.add_apply, Module.End.one_apply, ih, Nat.cast_succ, add_smul,
      one_smul]

theorem main_proof :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro V _ _ _ coeff _hcoeff_inj P P₀ hP₀ T hcomm hint h ev hh1 hhO hhecke
  -- Define `ℤ[√(-2)]`-integrality and mod-`ϖ` vanishing predicates on `V`
  let inO : V → Prop := fun v => ∀ n : ℕ, ∃ a b : ℤ, coeff v n = (a : ℂ) + (b : ℂ) * ω
  let inI : V → Prop := fun v =>
    ∀ n : ℕ, ∃ a b : ℤ, coeff v n = (a : ℂ) + (b : ℂ) * ω ∧ ((a - b : ℤ) : ZMod 3) = 0
  have h3Z : ((3 : ℤ) : ZMod 3) = 0 := by decide
  have inI_iff_inv : ∀ v : V, inI v ↔ inO (ϖ⁻¹ • v) := by
    intro v
    constructor
    · intro hv n
      obtain ⟨a, b, hab, hmod⟩ := hv n
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 3).mp hmod
      refine ⟨k + b, -k, ?_⟩
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hab]
      apply mul_left_cancel₀ ϖ_ne_zero
      rw [← mul_assoc, mul_inv_cancel₀ ϖ_ne_zero, one_mul]
      have hkC : (a : ℂ) - (b : ℂ) = 3 * (k : ℂ) := by exact_mod_cast hk
      push_cast
      unfold ϖ
      linear_combination hkC + (k : ℂ) * ω_sq
    · intro hv n
      obtain ⟨a', b', hab'⟩ := hv n
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hab'
      have hmul := congrArg (ϖ * ·) hab'
      rw [← mul_assoc, mul_inv_cancel₀ ϖ_ne_zero, one_mul] at hmul
      refine ⟨a' - 2 * b', a' + b', ?_, ?_⟩
      · rw [hmul]
        push_cast
        unfold ϖ
        linear_combination (b' : ℂ) * ω_sq
      · have : (a' - 2 * b' - (a' + b') : ℤ) = 3 * (-b') := by ring
        rw [this, Int.cast_mul, h3Z, zero_mul]
  have inI_zero : inI 0 := fun n => ⟨0, 0, by simp, by simp⟩
  have inI_add : ∀ {u v : V}, inI u → inI v → inI (u + v) := by
    intro u v hu hv n
    obtain ⟨a₁, b₁, h₁, hm₁⟩ := hu n
    obtain ⟨a₂, b₂, h₂, hm₂⟩ := hv n
    refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
    · rw [map_add, Pi.add_apply, h₁, h₂]; push_cast; ring
    · have : ((a₁ + a₂) - (b₁ + b₂) : ℤ) = (a₁ - b₁) + (a₂ - b₂) := by ring
      rw [this, Int.cast_add, hm₁, hm₂, add_zero]
  have inI_neg : ∀ {u : V}, inI u → inI (-u) := by
    intro u hu n
    obtain ⟨a, b, hab, hm⟩ := hu n
    refine ⟨-a, -b, ?_, ?_⟩
    · rw [map_neg, Pi.neg_apply, hab]; push_cast; ring
    · have : (-a - -b : ℤ) = -(a - b) := by ring
      rw [this, Int.cast_neg, hm, neg_zero]
  have hT_inI : ∀ p ∈ P, ∀ v : V, inI v → inI (T p v) := by
    intro p hp v hv
    rw [inI_iff_inv] at hv ⊢
    have hsmul : ϖ⁻¹ • T p v = T p (ϖ⁻¹ • v) := (map_smul (T p) ϖ⁻¹ v).symm
    rw [hsmul]
    exact hint p hp (ϖ⁻¹ • v) hv
  have hh_not_inI : ¬ inI h := by
    intro hhI
    obtain ⟨a, b, hab, hmod⟩ := hhI 1
    rw [hh1] at hab
    have h1eq : ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω = (a : ℂ) + (b : ℂ) * ω := by
      simpa using hab
    obtain ⟨ha, hb⟩ := zsqrt2_eq_iff h1eq
    subst ha; subst hb
    simp at hmod
  have hh_ne : h ≠ 0 := fun h0 => hh_not_inI (h0 ▸ inI_zero)
  have h3h_inI : inI ((3 : ℂ) • h) := by
    intro n
    obtain ⟨a, b, hab⟩ := hhO n
    refine ⟨3 * a, 3 * b, ?_, ?_⟩
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, hab]
      push_cast; unfold ω; ring
    · have : (3 * a - 3 * b : ℤ) = 3 * (a - b) := by ring
      rw [this, Int.cast_mul, h3Z, zero_mul]
  -- Build the commutative finite-dimensional `ℂ`-subalgebra `B_sub = ℂ[T p : p ∈ P]`
  let S_op : Set (Module.End ℂ V) := { X | ∃ p ∈ P, X = T p }
  have hS_comm : ∀ x ∈ S_op, ∀ y ∈ S_op, x * y = y * x := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact hcomm p hp q hq
  let B_sub : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ S_op
  have hB_comm : ∀ x y : B_sub, x * y = y * x := by
    have h1 : ∀ x ∈ B_sub, ∀ y ∈ S_op, x * y = y * x := by
      intro x hx y hy
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hS_comm x hx y hy
      | algebraMap c => simp [Algebra.commutes]
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    intro x y
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    change x.1 * y = y * x.1
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact h1 x.1 x.2 y hy
    | algebraMap c => simp [Algebra.commutes]
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  letI instCommRingB : CommRing B_sub :=
    { (inferInstance : Ring B_sub) with mul_comm := hB_comm }
  haveI : FiniteDimensional ℂ B_sub := show Module.Finite ℂ B_sub.toSubmodule from inferInstance
  haveI : Nontrivial B_sub := ⟨⟨1, 0, fun h10 => by
    have h10' : (1 : Module.End ℂ V) = 0 := congrArg Subtype.val h10
    exact hh_ne (by simpa using congrArg (fun X : Module.End ℂ V => X h) h10')⟩⟩
  -- Build the `ℤ`-subring `𝕋 = ℤ[T p : p ∈ P] ⊆ B_sub`
  let S_B : Set B_sub := { X | ∃ p ∈ P, X.1 = T p }
  let 𝕋 : Subring B_sub := Subring.closure S_B
  -- Show every `t ∈ 𝕋` preserves `inI`
  have h𝕋_inI : ∀ t : 𝕋, ∀ v : V, inI v → inI (t.1.1 v) := by
    let PresI : Subring B_sub := {
      carrier := { X : B_sub | ∀ v : V, inI v → inI (X.1 v) }
      zero_mem' := fun _ _ => inI_zero
      one_mem' := fun _ hv => hv
      add_mem' := fun h₁ h₂ v hv => inI_add (h₁ v hv) (h₂ v hv)
      neg_mem' := fun h₁ v hv => inI_neg (h₁ v hv)
      mul_mem' := fun h₁ h₂ v hv => h₁ _ (h₂ v hv) }
    have hle : 𝕋 ≤ PresI := by
      rw [Subring.closure_le]
      rintro X ⟨p, hp, hX⟩ v hv
      rw [hX]
      exact hT_inI p hp v hv
    exact fun t => hle t.2
  -- Define the ideal `𝔍 = { t ∈ 𝕋 | t h ∈ inI } ⊂ 𝕋` and take a maximal ideal `𝔪 ≥ 𝔍`
  let 𝔍 : Ideal 𝕋 := {
    carrier := { t : 𝕋 | inI (t.1.1 h) }
    zero_mem' := inI_zero
    add_mem' := fun h₁ h₂ => inI_add h₁ h₂
    smul_mem' := fun s _ hx => h𝕋_inI s _ hx }
  have h𝔍_ne_top : 𝔍 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝕋) ∈ 𝔍 := htop ▸ Submodule.mem_top
    exact hh_not_inI h1
  obtain ⟨𝔪, h𝔪_max, h𝔍_le_𝔪⟩ := Ideal.exists_le_maximal 𝔍 h𝔍_ne_top
  have h3_mem_𝔪 : (3 : 𝕋) ∈ 𝔪 := h𝔍_le_𝔪 <| by
    change inI (((3 : 𝕋) : B_sub).1 h)
    have h3eq : (((3 : 𝕋) : B_sub).1 h) = (3 : ℂ) • h := by
      change (((3 : ℕ) : Module.End ℂ V) h) = ((3 : ℕ) : ℂ) • h
      exact natCast_end_apply 3 h
    rw [h3eq]
    exact h3h_inI
  let gen : ∀ p ∈ P₀, 𝕋 := fun p hp₀ =>
    ⟨⟨T p, Algebra.subset_adjoin ⟨p, hP₀ hp₀, rfl⟩⟩, Subring.subset_closure ⟨p, hP₀ hp₀, rfl⟩⟩
  have hgen_mod : ∀ p (hp : p ∈ P₀), gen p hp - ((ev p).val : 𝕋) ∈ 𝔪 := by
    intro p hp₀
    apply h𝔍_le_𝔪
    change inI ((gen p hp₀ - ((ev p).val : 𝕋)).1.1 h)
    have hsub_eq : (gen p hp₀ - ((ev p).val : 𝕋)).1.1 h = T p h - ((ev p).val : ℂ) • h := by
      change T p h - (((ev p).val : Module.End ℂ V) h) = T p h - ((ev p).val : ℂ) • h
      rw [natCast_end_apply]
    rw [hsub_eq]
    intro n
    obtain ⟨a, b, hab, hmod⟩ := hhecke p hp₀ n
    refine ⟨a, b, ?_, hmod⟩
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold ω
    exact hab
  obtain ⟨g, χ, hg_ne, hg_eig, φ₀, hφ₀⟩ :=
    lift_maximal_to_zmod3 (B := B_sub) B_sub.val Subtype.val_injective 𝕋 𝔪 h𝔪_max h3_mem_𝔪
      P₀ gen ev hgen_mod
  let c : ℕ → ℂ := fun p =>
    if hp : p ∈ P then χ ⟨T p, Algebra.subset_adjoin ⟨p, hp, rfl⟩⟩ else 0
  have hgen_c : ∀ p (hp : p ∈ P₀), χ (gen p hp).1 = c p := by
    intro p hp₀
    simp [c, hP₀ hp₀, gen]
  have hset_eq : { z : ℂ | ∃ p ∈ P₀, z = c p } =
      { z : ℂ | ∃ (p : ℕ) (hp : p ∈ P₀), z = χ (gen p hp).1 } := by
    ext z
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, hp₀, rfl⟩; exact ⟨p, hp₀, (hgen_c p hp₀).symm⟩
    · rintro ⟨p, hp₀, rfl⟩; exact ⟨p, hp₀, hgen_c p hp₀⟩
  let e_sub : Subring.closure { z : ℂ | ∃ p ∈ P₀, z = c p } ≃+*
      Subring.closure { z : ℂ | ∃ (p : ℕ) (hp : p ∈ P₀), z = χ (gen p hp).1 } :=
    RingEquiv.subringCongr (by rw [hset_eq])
  refine ⟨g, c, hg_ne, ?_, φ₀.comp e_sub.toRingHom, ?_⟩
  · intro p hp
    let TpB : B_sub := ⟨T p, Algebra.subset_adjoin ⟨p, hp, rfl⟩⟩
    have hcp : c p = χ TpB := by simp [c, hp, TpB]
    rw [hcp]
    exact hg_eig TpB
  · intro p hp₀
    change φ₀ ⟨c p, _⟩ = ev p
    have heq : (⟨c p, (by rw [← hset_eq]; exact Subring.subset_closure ⟨p, hp₀, rfl⟩)⟩ :
        Subring.closure { z : ℂ | ∃ (p : ℕ) (hp : p ∈ P₀), z = χ (gen p hp).1 }) =
        ⟨χ (gen p hp₀).1, Subring.subset_closure ⟨p, hp₀, rfl⟩⟩ :=
      Subtype.ext (hgen_c p hp₀).symm
    rw [heq]
    exact hφ₀ p hp₀

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H4

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H4 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H4.main_proof
