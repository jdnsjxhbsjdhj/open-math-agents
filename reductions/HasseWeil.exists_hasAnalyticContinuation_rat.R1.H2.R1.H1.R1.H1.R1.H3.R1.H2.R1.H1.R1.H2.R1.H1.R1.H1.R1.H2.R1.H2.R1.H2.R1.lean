import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Nonvanishing using all powers of the character

Start with a common continuation statement for regularised ideal series.
Recover each nonprincipal function by taking its divided difference.
For the principal factor, deleting the Euler factors at the proper
modulus gives a zero at the origin.

If the given nonprincipal function vanished at one, it would cancel the
pole of the principal factor. Multiplication by the remaining twists
would give an entire function vanishing at zero. Positive signed forward
differences at real arguments above one rule this out by Taylor expansion.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

open scoped ComplexOrder


private lemma hec_bad_primes (K : Type) [Field K] [NumberField K]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) :
    ∃ S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}, S.Nonempty ∧
      ∀ P, P ∈ S ↔ f ≤ P.1 := by
  classical
  letI : Fintype {I : Ideal (𝓞 K) // I ∣ f} := UniqueFactorizationMonoid.fintypeSubtypeDvd f hf0
  have hfin : {P : {P : Ideal (𝓞 K) // P.IsMaximal} | f ≤ P.1}.Finite := by
    rw [← Set.finite_coe_iff]
    refine Finite.of_injective
      (fun P => (⟨P.1.1, Ideal.dvd_iff_le.mpr P.2⟩ : {I : Ideal (𝓞 K) // I ∣ f})) ?_
    intro P Q hPQ
    exact Subtype.ext (Subtype.ext
      (congrArg (fun u : {I : Ideal (𝓞 K) // I ∣ f} => u.1) hPQ))
  obtain ⟨M, hM, hMf⟩ := Ideal.exists_le_maximal f hf
  exact ⟨hfin.toFinset, ⟨⟨M, hM⟩, hfin.mem_toFinset.mpr hMf⟩, fun _ => hfin.mem_toFinset⟩

/-- Deleting the Euler factors at the primes of a proper modulus introduces
a zero at the origin. The finite correction is entire. -/
private lemma hec_delete (K : Type) [Field K] [NumberField K]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hp : ∀ s : ℝ, 1 < s → ∃ E : ℂ,
      HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
        1 - (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧ F s * E = (s : ℂ) - 1) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ Z 0 = 0 ∧ ∀ s : ℝ, 1 < s → ∃ E : ℂ,
      HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
        1 - (if IsCoprime P.1 f then (1 : ℂ) else 0) *
          (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧ Z s * E = (s : ℂ) - 1 := by
  classical
  obtain ⟨S, hS, hmem⟩ := hec_bad_primes K f hf0 hf
  have hbad (P : {P : Ideal (𝓞 K) // P.IsMaximal}) :
      P ∈ S ↔ ¬ IsCoprime P.1 f := by
    rw [hmem, Ideal.isCoprime_iff_sup_eq]
    constructor
    · intro h htop
      exact P.2.ne_top ((sup_eq_left.mpr h).symm.trans htop)
    · intro h
      exact le_sup_right.trans_eq (P.2.eq_of_le h le_sup_left).symm
  have hnorm (P : {P : Ideal (𝓞 K) // P.IsMaximal}) (hP : P ∈ S) :
      1 < (Ideal.absNorm P.1 : ℝ) := by
    have hn : P.1 ≠ ⊥ := fun he => hf0 (le_bot_iff.mp (((hmem P).mp hP).trans_eq he))
    have hn0 := Ideal.absNorm_eq_zero_iff.not.mpr hn
    have hn1 := Ideal.absNorm_eq_one_iff.not.mpr P.2.ne_top
    exact_mod_cast (show 1 < Ideal.absNorm P.1 by omega)
  let A (P : {P : Ideal (𝓞 K) // P.IsMaximal}) (z : ℂ) :=
    1 - Complex.exp ((Real.log (Ideal.absNorm P.1 : ℝ) : ℂ) * (-z))
  let Z (z : ℂ) := F z * ∏ P ∈ S, A P z
  refine ⟨Z, ?_, ?_, ?_⟩
  · have hd : Differentiable ℂ (fun z => ∏ P ∈ S, A P z) := by
      apply Differentiable.fun_finsetProd (f := A)
      intro P _
      unfold A
      fun_prop
    exact hF.mul hd
  · obtain ⟨P, hP⟩ := hS
    have hz : ∏ Q ∈ S, A Q 0 = 0 := Finset.prod_eq_zero hP (by simp [A])
    exact (congrArg (F 0 * ·) hz).trans (mul_zero _)
  · intro s hs
    obtain ⟨E, hE, hFE⟩ := hp s hs
    let L (P : {P : Ideal (𝓞 K) // P.IsMaximal}) :=
      1 - (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)
    let M (P : {P : Ideal (𝓞 K) // P.IsMaximal}) :=
      1 - (if IsCoprime P.1 f then (1 : ℂ) else 0) *
        (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)
    have hprod : HasProd L E := hE
    have hnz (P) (hP : P ∈ S) : L P ≠ 0 := by
      have hu := Real.rpow_lt_one_of_one_lt_of_neg (hnorm P hP) (show -s < 0 by linarith)
      unfold L
      apply sub_ne_zero.mpr
      rw [← Complex.ofReal_one]
      exact fun he => hu.ne' (Complex.ofReal_injective he)
    have heq (P) (hP : P ∉ S) : L P = M P := by
      have hc : IsCoprime P.1 f := Classical.byContradiction fun hn => hP ((hbad P).mpr hn)
      simp [L, M, hc]
    have hM : ∏ P ∈ S, M P = 1 :=
      Finset.prod_eq_one fun P hP => by simp [M, (hbad P).mp hP]
    have hZ : Z s = F s * ∏ P ∈ S, L P := by
      unfold Z
      apply congrArg (F s * ·)
      refine Finset.prod_congr rfl ?_
      intro P hP
      simp only [A, L, Real.rpow_def_of_pos (zero_lt_one.trans (hnorm P hP)),
        Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    have hn : ∏ P ∈ S, L P ≠ 0 := Finset.prod_ne_zero_iff.mpr hnz
    refine ⟨_, hprod.congr_cofinite₀ hnz heq, ?_⟩
    rw [hZ, hM, one_div, mul_mul_mul_comm, mul_inv_cancel₀ hn, mul_one, hFE]

private lemma land_assemble {ι : Type} (S : Finset ℕ) (a : ℕ → ℝ → ι → ℂ)
    (ha : ∀ j ∈ S, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℝ, 1 < s →
      ∃ E : ℂ, HasProd (a j s) E ∧ F s * E = 1) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s : ℝ, 1 < s →
      ∃ E : ℂ, HasProd (fun i => ∏ j ∈ S, a j s i) E ∧ G s * E = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, differentiable_const _, fun s _ => ⟨1, ?_, one_mul 1⟩⟩
    simp only [Finset.prod_empty]
    exact hasProd_one
  | @insert j S hj ih =>
    obtain ⟨F,hF,hf⟩ := ha j (Finset.mem_insert_self _ _)
    obtain ⟨G,hG,hg⟩ := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    refine ⟨fun z => F z * G z, hF.fun_mul hG, fun s hs => ?_⟩
    obtain ⟨u,hu,heu⟩ := hf s hs
    obtain ⟨v,hv,hev⟩ := hg s hs
    refine ⟨u*v, (hu.mul hv).congr_fun (fun i => Finset.prod_insert hj), ?_⟩
    rw [mul_mul_mul_comm, heu, hev, one_mul]

private lemma land_cancel {F Z : ℂ → ℂ} (hf : F 1 = 0) (s : ℝ)
    (u v : ℂ) (hu : F s * u = 1) (hv : Z s * v = (s : ℂ) - 1) :
    dslope F 1 s * Z s * (u*v) = 1 := by
  have h : ((s : ℂ) - 1) * dslope F 1 s = F s := by
    simpa only [smul_eq_mul, hf, sub_zero] using sub_smul_dslope F 1 (s : ℂ)
  calc
    _ = ((Z s * v) * dslope F 1 s) * u := by ring
    _ = 1 := by rw [hv, h, hu]

private lemma land_combine (m : ℕ) (hm : 1 < m) (a : ℕ → ℂ) :
    (∏ j ∈ Finset.range m, a j) =
      (∏ j ∈ (Finset.range (m-1)).erase 0, a j) * (a 0 * a (m-1)) := by
  have hz : 0 ∈ Finset.range (m-1) := Finset.mem_range.mpr (by omega)
  have e := Finset.prod_range_succ a (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
  rw [e, ← mul_assoc, Finset.prod_erase_mul _ _ hz]

/-- Analytic continuation of a regularised ideal series. A principal
character may have a pole before regularisation. For a nonprincipal
character the regularised series vanishes at 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ →
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0) →
      (∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), IsCoprime I f → χ I ^ n = 1) →
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        χ (Ideal.span {α}) = 1) →
      (∀ s : ℝ, 1 < s →
        Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s))) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ((∃ I : Ideal (𝓞 K), I ≠ 0 ∧ IsCoprime I f ∧ χ I ≠ 1) → F 1 = 0) ∧
        ∀ s : ℝ, 1 < s → F s = ((s : ℂ) - 1) *
          ∑' I : (Ideal (𝓞 K))⁰, χ I.1 * (((Ideal.absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ)

/-- Absolute convergence of the norm series and the Euler product
identity for a bounded multiplicative function on ideals. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ s : ℝ, 1 < s →
      Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s))) ∧
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I, ‖χ I‖ ≤ 1) → ∀ s : ℝ, 1 < s → ∃ E : ℂ,
        HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
          1 - χ P.1 * (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧
        (∑' I : (Ideal (𝓞 K))⁰, χ I.1 * (((Ideal.absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ)) * E = 1

/-- Complete monotonicity, expressed by positive signed forward differences,
of an Euler product taken over a complete cycle of twists. -/
def H3 : Prop :=
  ∀ (ι : Type) (m : ℕ), 0 < m → ∀ (q : ι → ℝ), (∀ i, 1 < q i) →
    ∀ c : ι → ℂ, (∀ i, c i = 0 ∨ c i ^ m = 1) → ∀ B : ℝ → ℂ,
      (∀ s : ℝ, 1 < s → ∃ E : ℂ, HasProd (fun i =>
        ∏ j ∈ Finset.range m, (1 - c i ^ (j + 1) * (((q i) ^ (-s) : ℝ) : ℂ))) E ∧ B s * E = 1) →
      1 ≤ B 2 ∧ ∀ l : List ℝ, (∀ t ∈ l, 0 < t) → ∀ x : ℝ, 1 < x →
        0 ≤ (l.foldr (fun h (g : ℝ → ℂ) => fun y => g y - g (y+h)) B) x

/-- Taylor expansion at 2 precludes a zero at 0 for an entire function
with all signed differences nonnegative to the right of 1 and value ≥ 1 at 2. -/
def H4 : Prop :=
  ∀ B : ℂ → ℂ, Differentiable ℂ B → 1 ≤ B 2 →
    (∀ l : List ℝ, (∀ t ∈ l, 0 < t) → ∀ x : ℝ, 1 < x →
      0 ≤ (l.foldr (fun h (g : ℝ → ℂ) => fun y => g y - g (y+h)) (fun y => B y)) x) →
    B 0 ≠ 0

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hreg heuler hprod htay
  have hL :
    ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ → f ≠ ⊤ →
      ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
        (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
        (∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0) →
        (∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), IsCoprime I f → χ I ^ n = 1) →
        (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
          χ (Ideal.span {α}) = 1) →
        (∃ I : Ideal (𝓞 K), IsCoprime I f ∧ χ I ≠ 1) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℝ, 1 < s → ∃ E : ℂ,
          HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
            1 - χ P.1 * (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧ F s * E = 1 := by
    intro K _ _ f hf0 hf χ h1 hm hz ho hp hnt
    obtain ⟨F,hF,hz1,he⟩ := hreg K f hf0 χ h1 hm hz ho hp (heuler K).1
    have hz' : F 1 = 0 := by
      obtain ⟨I,hI,hn⟩ := hnt
      apply hz1
      refine ⟨I,?_,hI,hn⟩
      intro hi
      apply hf
      simpa only [hi,Ideal.zero_eq_bot,bot_sup_eq] using hI.sup_eq
    have hd : Differentiable ℂ (dslope F 1) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hF.differentiableOn)
    have hbound (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
      obtain ⟨m,hm',he'⟩ := ho
      by_cases h : IsCoprime I f
      · exact (Complex.norm_eq_one_of_pow_eq_one (he' I h) hm'.ne').le
      · simp [hz I h]
    refine ⟨dslope F 1,hd,fun s hs => ?_⟩
    obtain ⟨E,hE,hFE⟩ := (heuler K).2 χ h1 hm hbound s hs
    have hs' : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
    have he' : ((s : ℂ) - 1) * dslope F 1 s = F s := by
      simpa only [smul_eq_mul,hz',sub_zero] using sub_smul_dslope F 1 (s : ℂ)
    refine ⟨E,hE,?_⟩
    apply mul_left_cancel₀ hs'
    rw [← mul_assoc,he',he s hs,mul_assoc,hFE]

  have hζ :
    ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ → f ≠ ⊤ →
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ Z 0 = 0 ∧ ∀ s : ℝ, 1 < s → ∃ E : ℂ,
        HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
          1 - (if IsCoprime P.1 f then (1 : ℂ) else 0) *
            (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧ Z s * E = (s : ℂ) - 1 := by
    intro K _ _ f hf0 hf
    have hone : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have hc (I : Ideal (𝓞 K)) : IsCoprime I (⊤ : Ideal (𝓞 K)) :=
      Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq I)
    obtain ⟨F,hF,_,hfe⟩ := hreg K ⊤ hone (fun _ => 1) rfl (fun _ _ => (one_mul _).symm)
      (fun I h => (h (hc I)).elim) ⟨1,one_pos,fun _ _ => pow_one _⟩
      (fun _ _ _ _ => rfl) (heuler K).1
    refine hec_delete K f hf0 hf F hF (fun s hs => ?_)
    obtain ⟨E,hE,hFE⟩ := (heuler K).2 (fun _ => 1) rfl (fun _ _ => (one_mul _).symm)
      (fun _ => (norm_one (α := ℂ)).le) s hs
    refine ⟨E,by simpa only [one_mul] using hE,?_⟩
    rw [hfe s hs,mul_assoc,hFE,mul_one]

  intro K _ _ f hf0 hf χ h1 hmul hzero hord hprin hnt
  obtain ⟨F,hF,hFE⟩ := hL K f hf0 hf χ h1 hmul hzero hord hprin hnt
  have hne : F 1 ≠ 0 := by
    intro hz
    let m := Nat.find hord
    have hm : 0 < m := (Nat.find_spec hord).1
    have hp : ∀ J : Ideal (𝓞 K), IsCoprime J f → χ J ^ m = 1 := (Nat.find_spec hord).2
    have hm' : 1 < m := by
      obtain ⟨J,hJ,hne⟩ := hnt
      by_contra h
      have he : m = 1 := by omega
      exact hne (by simpa only [he, pow_one] using hp J hJ)
    let T := {P : Ideal (𝓞 K) // P.IsMaximal}
    let q := fun P : T => (Ideal.absNorm P.1 : ℝ)
    let c := fun P : T => χ P.1
    have hq (P : T) : 1 < q P := by
      haveI : P.1.IsMaximal := P.2
      obtain ⟨p,n,hn,_,hp',he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
      have hx : 1 < Ideal.absNorm P.1 := by
        rw [he]
        exact hp'.one_lt.trans_le (Nat.le_self_pow hn.ne' p)
      dsimp only [q]
      exact_mod_cast hx
    have hc (P : T) : c P = 0 ∨ c P ^ m = 1 := by
      by_cases h : IsCoprime P.1 f
      · exact .inr (hp _ h)
      · exact .inl (hzero _ h)
    let a (j : ℕ) (s : ℝ) (P : T) := 1 - c P ^ (j+1) * ((q P ^ (-s) : ℝ) : ℂ)
    let S := (Finset.range (m-1)).erase 0
    have htw (j : ℕ) (hj : j ∈ S) : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        ∀ s : ℝ, 1 < s → ∃ E : ℂ, HasProd (a j s) E ∧ G s * E = 1 := by
      have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      refine hL K f hf0 hf (fun J => χ J ^ (j+1)) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [h1, one_pow]
      · intro I J
        rw [hmul, mul_pow]
      · intro J hJ
        simp [hzero _ hJ]
      · refine ⟨m, hm, fun J hJ => ?_⟩
        rw [← pow_mul, Nat.mul_comm, pow_mul, hp J hJ, one_pow]
      · intro α hα hα' hα''
        rw [hprin α hα hα' hα'', one_pow]
      · by_contra! hn
        exact Nat.find_min hord (show j+1 < m by omega) ⟨by omega,hn⟩
    obtain ⟨G,hG,hGE⟩ := land_assemble S a htw
    obtain ⟨Z,hZ,hZ0,hZE⟩ := hζ K f hf0 hf
    let B (z : ℂ) := G z * (dslope F 1 z * Z z)
    have hd : Differentiable ℂ (dslope F 1) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (Filter.univ_mem)).mpr hF.differentiableOn)
    have hB : Differentiable ℂ B := hG.fun_mul (hd.fun_mul hZ)
    have he (s : ℝ) (hs : 1 < s) : ∃ E : ℂ, HasProd
        (fun P => ∏ j ∈ Finset.range m, a j s P) E ∧ B s * E = 1 := by
      obtain ⟨u,hu,hu'⟩ := hFE s hs
      obtain ⟨v,hv,hv'⟩ := hZE s hs
      obtain ⟨w,hw,hw'⟩ := hGE s hs
      refine ⟨w * (u*v), (hw.mul (hu.mul hv)).congr_fun ?_, ?_⟩
      · intro P
        have hc' : c P ^ m = if IsCoprime P.1 f then (1 : ℂ) else 0 := by
          split
          · exact hp _ (by assumption)
          · rw [show c P = 0 from hzero _ (by assumption), zero_pow hm.ne']
        rw [land_combine m hm' (fun j => a j s P)]
        dsimp only [a, S]
        rw [Nat.sub_add_cancel hm, hc', pow_one]
      · dsimp only [B]
        rw [mul_mul_mul_comm,hw',one_mul]
        exact land_cancel hz s u v hu' hv'
    obtain ⟨hpos,hdiff⟩ := hprod T m hm q hq c hc (fun y => B y) he
    apply htay B hB (by simpa only [Complex.ofReal_ofNat] using hpos) hdiff
    simp only [B, hZ0, mul_zero]
  refine ⟨(F 1)⁻¹, inv_ne_zero hne, ?_⟩
  have hcont : Tendsto (fun s : ℝ => F s) (𝓝[>] 1) (𝓝 (F 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Function.comp_def,Complex.ofReal_one] using
      (hF.continuous.comp Complex.continuous_ofReal).tendsto 1
  apply (hcont.inv₀ hne).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨E,hE,he⟩ := hFE s hs
  exact (inv_eq_of_mul_eq_one_right he).trans hE.tprod_eq.symm

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
