import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R2.H3.R1 of step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R2.H3
-- Credit: @Rexarrior

-- Adapted from @ItsNotTheGabs, the complete-local part of
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6c8579ee56d9bb398bcfc5e52273ca97e416faa/reductions/SerreMultiplicityConjectures.supportDim_add_supportDim_le_ringKrullDim.R1.lean
-- H2 packages a ramified presentation with cancellation on its kernel.
-- The two lifted quotient dimensions are unchanged. Equality in the ambient
-- dimension bound would force strictly positive multiplicity and also zero.

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2_H3_R1

open IsLocalRing Module TensorProduct Ideal

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R],
    ((ringChar (ResidueField R) : R) = 0 ∨
      (ringChar (ResidueField R) : R) ∉ maximalIdeal R ^ 2) →
    ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
      (P ⊔ Q).radical = maximalIdeal R →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R ∧
      ((ringChar (ResidueField R) : R) ≠ 0 →
        ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R →
        0 < Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q))

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R],
    (ringChar (ResidueField R) : R) ≠ 0 →
    (ringChar (ResidueField R) : R) ∈ maximalIdeal R ^ 2 →
    ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (_ : IsAdicComplete (maximalIdeal S) S) (g : S) (f : S →+* R),
      (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2 ∧
      g ∈ maximalIdeal S ∧ g ≠ 0 ∧
      Function.Surjective f ∧ RingHom.ker f = Ideal.span {g} ∧
      ringKrullDim S = ringKrullDim R + 1 ∧
      ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
        g ∈ P → g ∈ Q → (P ⊔ Q).radical = maximalIdeal S →
        Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

lemma exists_ltSeries_of_krullDim_eq_natCast {α : Type*} [Preorder α] {n : ℕ}
    (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ c : LTSeries α, c.length = n := by
  have hne : Nonempty α := by
    rw [← Order.krullDim_ne_bot_iff, h]
    exact WithBot.coe_ne_bot
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact ⟨RelSeries.singleton _ a, rfl⟩
  | succ k =>
    by_contra hno
    push Not at hno
    have hle : Order.krullDim α ≤ (k : WithBot ℕ∞) := by
      rw [Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun c => ?_
      have hc_le : (c.length : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries α => (s.length : ℕ∞)) c)
      have hc_nat : c.length ≤ k + 1 := by exact_mod_cast hc_le
      have hc_lt : c.length < k + 1 := lt_of_le_of_ne hc_nat (hno c)
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hc_lt)
    rw [h] at hle
    have : k + 1 ≤ k := by exact_mod_cast hle
    omega

lemma ringKrullDim_quotient_eq_natCast {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ n : ℕ, ringKrullDim (R ⧸ I) = (n : WithBot ℕ∞) := by
  have hle : ringKrullDim (R ⧸ I) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_quotient_le I).trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hne_bot : ringKrullDim (R ⧸ I) ≠ ⊥ := by
    intro hbot
    have hnn := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I)
    rw [hbot] at hnn
    exact absurd hnn (by decide)
  cases h : ringKrullDim (R ⧸ I) with
  | bot => exact absurd h hne_bot
  | coe e =>
    cases e with
    | top =>
      rw [h] at hle
      have htop : (⊤ : ℕ∞) ≤ ((maximalIdeal R).spanFinrank : ℕ∞) := WithBot.coe_le_coe.mp hle
      exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    | coe n =>
      exact ⟨n, rfl⟩

lemma exists_prime_ge_with_ringKrullDim_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ (P : Ideal R) (_ : P.IsPrime), I ≤ P ∧ ringKrullDim (R ⧸ P) = ringKrullDim (R ⧸ I) := by
  obtain ⟨n, hn⟩ := ringKrullDim_quotient_eq_natCast I hI
  have hkd : Order.krullDim (PrimeSpectrum.zeroLocus (I : Set R)) = (n : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient, hn]
  obtain ⟨c, hc⟩ := exists_ltSeries_of_krullDim_eq_natCast hkd
  let P : Ideal R := c.head.1.asIdeal
  have hIP : I ≤ P := fun x hx => c.head.2 hx
  refine ⟨P, c.head.1.isPrime, hIP, le_antisymm ?_ ?_⟩
  · exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIP)
  · rw [hn, ringKrullDim_quotient, Order.krullDim]
    let c' : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)) :=
      { length := c.length
        toFun := fun i => ⟨(c i).1, by
          simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
          exact c.monotone (Fin.zero_le i)⟩
        step := fun i => c.step i }
    have hge : (c'.length : WithBot ℕ∞) ≤
        ⨆ s : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)), (s.length : WithBot ℕ∞) :=
      le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)) =>
        (s.length : WithBot ℕ∞)) c'
    simpa [c', hc] using hge


lemma prime_dim_ineq_of_complete (h2 : H1) (h3 : H2)
    (R : Type) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal R) :
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R := by
  by_cases hchar : (ringChar (ResidueField R) : R) = 0 ∨
      (ringChar (ResidueField R) : R) ∉ maximalIdeal R ^ 2
  · exact (h2 R hchar P Q hPQ).1
  · push Not at hchar
    obtain ⟨S, hCommS, hRegS, hCompS, g, f, hunram, _hg_mem, _hg_ne, hf_surj, hf_ker, hdimS, cancel⟩ :=
      h3 R hchar.1 hchar.2
    let _ : CommRing S := hCommS
    have : IsRegularLocalRing S := hRegS
    have : IsAdicComplete (maximalIdeal S) S := hCompS
    let P' : Ideal S := P.comap f
    let Q' : Ideal S := Q.comap f
    have : P'.IsPrime := Ideal.comap_isPrime f P
    have : Q'.IsPrime := Ideal.comap_isPrime f Q
    have hgP : g ∈ P' := by
      have : g ∈ RingHom.ker f := hf_ker ▸ Ideal.subset_span rfl
      show f g ∈ P
      rw [RingHom.mem_ker.mp this]
      exact P.zero_mem
    have hgQ : g ∈ Q' := by
      have : g ∈ RingHom.ker f := hf_ker ▸ Ideal.subset_span rfl
      show f g ∈ Q
      rw [RingHom.mem_ker.mp this]
      exact Q.zero_mem
    have hPQ' : (P' ⊔ Q').radical = maximalIdeal S := by
      refine le_antisymm ?_ ?_
      · rw [← Ideal.IsPrime.radical (IsLocalRing.maximalIdeal.isMaximal S).isPrime]
        exact Ideal.radical_mono (sup_le (IsLocalRing.le_maximalIdeal ‹P'.IsPrime›.ne_top)
          (IsLocalRing.le_maximalIdeal ‹Q'.IsPrime›.ne_top))
      · rw [Ideal.radical_eq_sInf, le_sInf_iff]
        intro r ⟨hPQr, hrPrime⟩
        have hker_le : RingHom.ker f ≤ r := by
          rw [hf_ker, Ideal.span_le, Set.singleton_subset_iff]
          exact hPQr (Ideal.mem_sup_left hgP)
        have hrmap_prime : (r.map f).IsPrime :=
          Ideal.map_isPrime_of_surjective hf_surj hker_le
        have hPQ_le_rmap : P ⊔ Q ≤ r.map f := by
          refine sup_le ?_ ?_
          · intro x hx
            obtain ⟨y, rfl⟩ := hf_surj x
            exact Ideal.mem_map_of_mem f (hPQr (Ideal.mem_sup_left hx))
          · intro x hx
            obtain ⟨y, rfl⟩ := hf_surj x
            exact Ideal.mem_map_of_mem f (hPQr (Ideal.mem_sup_right hx))
        have hrmap_eq : r.map f = maximalIdeal R := by
          refine le_antisymm (IsLocalRing.le_maximalIdeal hrmap_prime.ne_top) ?_
          rw [← hPQ, ← hrmap_prime.radical]
          exact Ideal.radical_mono hPQ_le_rmap
        have hmax_comap : ((maximalIdeal R).comap f).IsMaximal :=
          Ideal.comap_isMaximal_of_surjective f hf_surj
        have hcomap_max : (maximalIdeal R).comap f = maximalIdeal S :=
          IsLocalRing.eq_maximalIdeal hmax_comap
        rw [← hcomap_max, ← hrmap_eq, Ideal.comap_map_of_surjective' f hf_surj,
          sup_eq_left.mpr hker_le]
    have hdimP : ringKrullDim (S ⧸ P') = ringKrullDim (R ⧸ P) := by
      let gP : S →+* R ⧸ P := (Ideal.Quotient.mk P).comp f
      have hgP_surj : Function.Surjective gP := Ideal.Quotient.mk_surjective.comp hf_surj
      have hgP_ker : RingHom.ker gP = P' := by
        ext x
        simp [gP, P', Ideal.Quotient.eq_zero_iff_mem]
      exact ringKrullDim_eq_of_ringEquiv
        ((Ideal.quotEquivOfEq hgP_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hgP_surj))
    have hdimQ : ringKrullDim (S ⧸ Q') = ringKrullDim (R ⧸ Q) := by
      let gQ : S →+* R ⧸ Q := (Ideal.Quotient.mk Q).comp f
      have hgQ_surj : Function.Surjective gQ := Ideal.Quotient.mk_surjective.comp hf_surj
      have hgQ_ker : RingHom.ker gQ = Q' := by
        ext x
        simp [gQ, Q', Ideal.Quotient.eq_zero_iff_mem]
      exact ringKrullDim_eq_of_ringEquiv
        ((Ideal.quotEquivOfEq hgQ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hgQ_surj))
    have hS_res := h2 S (Or.inr hunram) P' Q' hPQ'
    have hcharS_ne : (ringChar (ResidueField S) : S) ≠ 0 := fun h0 =>
      hunram (h0.symm ▸ (maximalIdeal S ^ 2).zero_mem)
    have hchi_zero : Module.intersectionMultiplicity S (S ⧸ P') (S ⧸ Q') = 0 :=
      cancel P' Q' hgP hgQ hPQ'
    have hne_eq : ringKrullDim (S ⧸ P') + ringKrullDim (S ⧸ Q') ≠ ringKrullDim S := fun heq => by
      have hpos := hS_res.2 hcharS_ne heq
      rw [hchi_zero] at hpos
      exact lt_irrefl 0 hpos
    have hle_S : ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R + 1 := by
      rw [← hdimP, ← hdimQ, ← hdimS]
      exact hS_res.1
    have hne_S : ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) ≠ ringKrullDim R + 1 := by
      rw [← hdimP, ← hdimQ, ← hdimS]
      exact hne_eq
    obtain ⟨nP, hnP⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
    obtain ⟨nQ, hnQ⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
    have hnR : ringKrullDim R = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
      ((isRegularLocalRing_iff R).mp ‹IsRegularLocalRing R›).symm
    rw [hnP, hnQ, hnR] at hle_S hne_S ⊢
    have hle_nat : nP + nQ ≤ (maximalIdeal R).spanFinrank + 1 := by exact_mod_cast hle_S
    have hne_nat : nP + nQ ≠ (maximalIdeal R).spanFinrank + 1 := fun h => by
      apply hne_S
      exact_mod_cast h
    have : nP + nQ ≤ (maximalIdeal R).spanFinrank := by omega
    exact_mod_cast this


theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2.H3 := by
  intro base lift R _ _ _ P Q _ _ _ _ meet
  exact prime_dim_ineq_of_complete base lift R P Q meet

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2_H3_R1
