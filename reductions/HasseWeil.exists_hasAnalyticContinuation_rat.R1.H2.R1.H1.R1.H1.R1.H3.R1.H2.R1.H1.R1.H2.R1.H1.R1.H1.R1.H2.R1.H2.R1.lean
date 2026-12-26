import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Degree-one primes in a narrow ray class

Apply finite character orthogonality to the proposed class. If all
eligible primes miss it, the principal prime sum differs from a finite
combination of nonprincipal sums by a series converging absolutely at
one. The nonprincipal sums have limits by the logarithm of their Euler
products. This contradicts divergence of the principal sum.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

/-- Finite narrow ray quotient. Its values away from the modulus determine
equivalence up to totally positive generators congruent to one. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ → f ≠ ⊤ →
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (φ : Ideal (𝓞 K) → G),
      (∀ g : G, ∃ I : Ideal (𝓞 K), IsCoprime I f ∧ φ I = g) ∧
      φ 1 = 1 ∧
      (∀ I J : Ideal (𝓞 K), IsCoprime I f → IsCoprime J f → φ (I * J) = φ I * φ J) ∧
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1) ∧
      ∀ I J : Ideal (𝓞 K), IsCoprime I f → IsCoprime J f → φ I = φ J →
        ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ α - 1 ∈ f ∧ β - 1 ∈ f ∧
          (∀ τ : K →+* ℝ, 0 < τ (α : K)) ∧ (∀ τ : K →+* ℝ, 0 < τ (β : K)) ∧
          Ideal.span {α} * I = Ideal.span {β} * J

/-- Nonvanishing at one for reciprocal Euler products of nonprincipal finite
order Hecke characters. The modulus can include real places through the
positivity condition. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ → f ≠ ⊤ →
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0) →
      (∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), IsCoprime I f → χ I ^ n = 1) →
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        χ (Ideal.span {α}) = 1) →
      (∃ I : Ideal (𝓞 K), IsCoprime I f ∧ χ I ≠ 1) →
      ∃ w : ℂ, w ≠ 0 ∧ Tendsto
        (fun s : ℝ => ∏' P : {P : Ideal (𝓞 K) // P.IsMaximal},
          (1 - χ P.1 * (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ))) (𝓝[>] 1) (𝓝 w)

/-- Convergence to the right of one, divergence at one and absolute convergence
of the terms discarded by the degree and avoidance conditions. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ s : ℝ, 1 < s → Summable (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
      (Ideal.absNorm P.1 : ℝ) ^ (-s))) ∧
    (¬ Summable (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => (Ideal.absNorm P.1 : ℝ)⁻¹)) ∧
    ∀ (f : Ideal (𝓞 K)), f ≠ ⊥ → ∀ m : ℕ, m ≠ 0 →
      Summable (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
        if (Ideal.absNorm P.1).Prime ∧ ¬ Ideal.absNorm P.1 ∣ m ∧ IsCoprime P.1 f
        then (0 : ℝ) else (Ideal.absNorm P.1 : ℝ)⁻¹)

/-- The passage from a nonvanishing Euler product to a finite prime sum limit. -/
def H4 : Prop :=
  ∀ (ι : Type) (q : ι → ℕ) (χ : ι → ℂ), (∀ i, 2 ≤ q i) → (∀ i, ‖χ i‖ ≤ 1) →
    (∀ s : ℝ, 1 < s → Summable (fun i => (q i : ℝ) ^ (-s))) →
    (∃ w : ℂ, w ≠ 0 ∧ Tendsto
      (fun s : ℝ => ∏' i, (1 - χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ))) (𝓝[>] 1) (𝓝 w)) →
    ∃ z : ℂ, Tendsto (fun s : ℝ => ∑' i, χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 z)


open scoped Classical

lemma ray_orth (G : Type) [CommGroup G] [Finite G] [Fintype (G →* ℂˣ)]
    (x y : G) (hne : x ≠ y) :
    (∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, (χ (x⁻¹*y) : ℂ)) = -1 := by
  let z := x⁻¹*y
  have hz : z ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hz
  have hψ' : (ψ z : ℂ) ≠ 1 := fun h => hψ (Units.ext h)
  let F : (G →* ℂˣ) → ℂ := fun χ => (χ z : ℂ)
  have hsum : ∑ χ, F χ = 0 := by
    refine eq_zero_of_mul_eq_self_left hψ' ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ψ) (fun χ => (ψ z : ℂ) * F χ) F (fun _ => rfl)
  have hs := Finset.sum_erase_add (Finset.univ : Finset (G →* ℂˣ)) F (Finset.mem_univ 1)
  rw [hsum, show F 1 = 1 from rfl] at hs
  exact eq_neg_of_add_eq_zero_left hs

lemma ray_unimod {G : Type} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (x : G) :
    ‖(χ x : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G) ?_ Nat.card_pos.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]

/-- A finite character sum has a finite limit if each of its terms does. -/
private lemma ray_add_limits {ι κ : Type} (q : ι → ℕ)
    (hs : ∀ s : ℝ, 1 < s → Summable (fun i => (q i : ℝ) ^ (-s)))
    (b : κ → ι → ℂ) (T : Finset κ)
    (hb : ∀ j ∈ T, ∀ i, ‖b j i‖ ≤ 1)
    (hl : ∀ j ∈ T, ∃ v : ℂ, Tendsto
      (fun s : ℝ => ∑' i, b j i * (((q i : ℝ)^(-s) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 v)) :
    (∀ s : ℝ, 1 < s → Summable
      (fun i => (∑ j ∈ T, b j i) * (((q i : ℝ)^(-s) : ℝ) : ℂ))) ∧
    ∃ z : ℂ, Tendsto
      (fun s : ℝ => ∑' i, (∑ j ∈ T, b j i) * (((q i : ℝ)^(-s) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 z) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,zero_mul,tsum_zero]
    exact ⟨fun _ _ => summable_zero,0,tendsto_const_nhds⟩
  | @insert j T hj ih =>
    obtain ⟨hTs,z,hT⟩ := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
      (fun k hk => hl k (Finset.mem_insert_of_mem hk))
    obtain ⟨v,hv⟩ := hl j (Finset.mem_insert_self _ _)
    have hjs (s : ℝ) (h : 1 < s) :
        Summable (fun i => b j i * (((q i : ℝ)^(-s) : ℝ) : ℂ)) := by
      apply Summable.of_norm_bounded (hs s h)
      intro i
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (hb j (Finset.mem_insert_self _ _) i)
    simp only [Finset.sum_insert hj,add_mul]
    refine ⟨fun s h => (hjs s h).add (hTs s h),v+z,(hv.add hT).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s h
    exact ((hjs s h).tsum_add (hTs s h)).symm

private lemma ray_contradiction {ι κ : Type} (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hs : ∀ s : ℝ, 1 < s → Summable (fun i => (q i : ℝ) ^ (-s)))
    (hdiv : ¬ Summable (fun i => (q i : ℝ)⁻¹))
    (E : ι → Prop) [DecidablePred E]
    (he : Summable (fun i => if E i then (0 : ℝ) else (q i : ℝ)⁻¹))
    (b : κ → ι → ℂ) (T : Finset κ)
    (hb : ∀ j ∈ T, ∀ i, ‖b j i‖ ≤ 1)
    (hl : ∀ j ∈ T, ∃ v : ℂ, Tendsto
      (fun s : ℝ => ∑' i, b j i * (((q i : ℝ)^(-s) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 v))
    (hz : ∀ i, E i → (∑ j ∈ T, b j i) = -1) : False := by
  obtain ⟨hTs,v,hv⟩ := ray_add_limits q hs b T hb hl
  let c (i : ι) := (1 : ℂ) + ∑ j ∈ T, b j i
  let g (i : ι) (s : ℝ) := c i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  have hp (i : ι) : 1 ≤ (q i : ℝ) := by exact_mod_cast one_le_two.trans (hq i)
  have hpos (i : ι) : 0 < (q i : ℝ) := zero_lt_one.trans_le (hp i)
  have hc (i : ι) : ‖c i‖ ≤ 1 + T.card := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
    simpa using Finset.sum_le_sum (s := T) (fun j h => hb j h i)
  have hgc : ContinuousOn (fun s => ∑' i, g i s) (Set.Ici 1) := by
    apply continuousOn_tsum (f := g) _ (he.mul_left (1 + (T.card : ℝ)))
    · intro i s h
      dsimp only [g]
      by_cases ht : E i
      · simp [ht,c,hz i ht]
      rw [if_neg ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (hc i) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (hp i) (neg_le_neg h)
    · intro i
      dsimp only [g]
      fun_prop (disch := exact (hpos i).ne')
  have hg : Tendsto (fun s => ∑' i, g i s) (𝓝[>] 1) (𝓝 (∑' i, g i 1)) :=
    (hgc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hlim : Tendsto (fun s : ℝ => (↑(∑' i, (q i : ℝ)^(-s)) : ℂ))
      (𝓝[>] 1) (𝓝 ((∑' i, g i 1) - v)) := by
    refine (hg.sub hv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s h
    have hu : Summable (fun i => (((q i : ℝ)^(-s) : ℝ) : ℂ)) := by
      apply Summable.of_norm_bounded (hs s h)
      intro i
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    dsimp only [g,c]
    simp only [add_mul, one_mul,hu.tsum_add (hTs s h), add_sub_cancel_right,Complex.ofReal_tsum]
  have hlim' : Tendsto (fun s : ℝ => ∑' i, (q i : ℝ)^(-s))
      (𝓝[>] 1) (𝓝 ((∑' i, g i 1) - v).re) := Complex.continuous_re.continuousAt.tendsto.comp hlim
  apply hdiv
  refine summable_of_sum_le (c := ((∑' i, g i 1) - v).re) (fun i => by positivity) ?_
  intro S
  have hpartial : Tendsto (fun s : ℝ => ∑ i ∈ S, (q i : ℝ)^(-s))
      (𝓝[>] 1) (𝓝 (∑ i ∈ S, (q i : ℝ)⁻¹)) := by
    refine tendsto_finsetSum S (fun i _ => ?_)
    rw [← Real.rpow_neg_one]
    exact (show Continuous (fun s : ℝ => (q i : ℝ)^(-s)) by
      fun_prop (disch := exact (hpos i).ne')).continuousWithinAt
  apply le_of_tendsto_of_tendsto hpartial hlim'
  filter_upwards [self_mem_nhdsWithin] with s h
  exact (hs s h).sum_le_tsum S (fun i _ => by positivity)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hclass hL hs he K _ _ f I hf0 hf hI m hm
  obtain ⟨G,instG,hfin,φ,hsur,h1,hmul,hprin,heq⟩ := hclass K f hf0 hf
  letI : CommGroup G := instG
  letI : Finite G := hfin
  letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let T : Finset (G →* ℂˣ) := Finset.univ.erase 1
  let χ (c : G →* ℂˣ) (J : Ideal (𝓞 K)) : ℂ := if IsCoprime J f then (c (φ J) : ℂ) else 0
  let b (c : G →* ℂˣ) (P : {P : Ideal (𝓞 K) // P.IsMaximal}) : ℂ :=
    (c ((φ I)⁻¹) : ℂ) * χ c P.1
  have hn (c : G →* ℂˣ) (J : Ideal (𝓞 K)) : ‖χ c J‖ ≤ 1 := by
    dsimp only [χ]
    split <;> simp [ray_unimod]
  have hspan (α : 𝓞 K) (hα : α - 1 ∈ f) : IsCoprime (Ideal.span {α}) f := by
    rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
    have hu : α ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have hv : α - 1 ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_right hα
    simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ f).sub_mem hu hv
  obtain ⟨hconv,hdiv,homit⟩ := hs K
  have hnorm (P : {P : Ideal (𝓞 K) // P.IsMaximal}) : 2 ≤ Ideal.absNorm P.1 := by
    haveI : P.1.IsMaximal := P.2
    obtain ⟨p,n,hpos,_,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
    rw [hn]
    exact hp.two_le.trans (Nat.le_self_pow hpos.ne' p)
  by_contra hbad
  let E := fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
    (Ideal.absNorm P.1).Prime ∧ ¬ Ideal.absNorm P.1 ∣ m ∧ IsCoprime P.1 f
  letI : DecidablePred E := fun P =>
    show Decidable ((Ideal.absNorm P.1).Prime ∧ ¬ Ideal.absNorm P.1 ∣ m ∧ IsCoprime P.1 f) from inferInstance
  refine ray_contradiction (ι := {P : Ideal (𝓞 K) // P.IsMaximal}) (κ := G →* ℂˣ)
    (fun P => Ideal.absNorm P.1) hnorm hconv hdiv E (homit f hf0 m hm) b T ?_ ?_ ?_
  · intro c _ P
    dsimp only [b]
    rw [norm_mul, ray_unimod, one_mul]
    exact hn c P.1
  · intro c hc
    have hc' : c ≠ 1 := (Finset.mem_erase.mp hc).1
    have hχ : χ c 1 = 1 := by simp only [χ,if_pos isCoprime_one_left,h1,map_one,Units.val_one]
    have hmul' (J J' : Ideal (𝓞 K)) : χ c (J*J') = χ c J * χ c J' := by
      by_cases h : IsCoprime J f
      · by_cases h' : IsCoprime J' f
        · simp [χ,h,h',h.mul_left h',hmul J J' h h']
        · simp [χ,IsCoprime.mul_left_iff,h']
      · simp [χ,IsCoprime.mul_left_iff,h]
    have hzero (J : Ideal (𝓞 K)) (h : ¬ IsCoprime J f) : χ c J = 0 := if_neg h
    have hpow (J : Ideal (𝓞 K)) (h : IsCoprime J f) : χ c J ^ Nat.card G = 1 := by
      dsimp only [χ]
      rw [if_pos h,← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    have hunit (α : 𝓞 K) (ha : α ≠ 0) (ha' : α - 1 ∈ f)
        (ht : ∀ τ : K →+* ℝ, 0 < τ (α : K)) : χ c (Ideal.span {α}) = 1 := by
      simp [χ,hspan α ha',hprin α ha ha' ht]
    have hnt : ∃ J : Ideal (𝓞 K), IsCoprime J f ∧ χ c J ≠ 1 := by
      by_contra! h
      apply hc'
      apply MonoidHom.ext
      intro x
      apply Units.ext
      obtain ⟨J,hJ,rfl⟩ := hsur x
      simpa only [χ,if_pos hJ, MonoidHom.one_apply, Units.val_one] using h J hJ
    obtain ⟨v,hv⟩ := he {P : Ideal (𝓞 K) // P.IsMaximal} (fun P => Ideal.absNorm P.1) (fun P => χ c P.1) hnorm (fun P => hn c P.1) hconv
      (hL K f hf0 hf (χ c) hχ hmul' hzero ⟨Nat.card G,Nat.card_pos,hpow⟩ hunit hnt)
    refine ⟨(c ((φ I)⁻¹) : ℂ) * v,?_⟩
    simpa only [b,mul_assoc,tsum_mul_left] using hv.const_mul (c ((φ I)⁻¹) : ℂ)
  · intro P h
    have hne : φ I ≠ φ P.1 :=
      fun ha => hbad ⟨P.1,P.2,h.1,h.2.1,h.2.2,heq I P.1 hI h.2.2 ha⟩
    simpa only [b,χ,if_pos h.2.2,map_mul,Units.val_mul,T] using ray_orth G (φ I) (φ P.1) hne

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
