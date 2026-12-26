import OMAReductions.R_wpc_generalized_ramanujan_R2

-- Reduction wpc-generalized-ramanujan.R2.H2.R1 of step wpc-generalized-ramanujan.R2.H2
-- Credit: @winsid96

/-
Focus on two local statements for an unramified spherical eigenform.
First ask for a factorization with reciprocally paired magnitudes,
as suggested by unitarity. Second consider the power sums of the
parameters, counted with multiplicity. For some fixed cutoff every
starting index should admit L consecutive blocks of length floor(n/2)
with fewer than L entries over the cutoff in total.

If any parameter is expanding, at most floor(n/2) parameters expand.
The others contribute a bounded error. Finite differences isolate an
expanding term even in the presence of repeated parameters. Thus
every sufficiently late block contributes a large entry, a contradiction.

The argument does not require the exception for projectively periodic
parameters. Neither local statement is assumed proved.
-/

namespace OMA.R_wpc_generalized_ramanujan_R2_H2_R1

open Finset
open scoped Classical

open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain

/-- Local unitarity in terms of the multiset of magnitudes.
No bound is placed on the members of a reciprocal pair. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
    ∃ (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ X : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c X =
        ∏ i, (X - z i)) ∧ ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1

/-- An upper bound on the frequency of large local power sums.
For some fixed cutoff, every starting point admits a stretch of
L consecutive blocks of length floor(n/2) with fewer than L exceedances. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
    ∀ z : Fin n → ℂ, (∀ X : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c X =
      ∏ i, (X - z i)) →
    ∃ C : ℝ, ∀ M : ℕ, ∃ L : ℕ,
      #{m ∈ Ico M (M+n/2*L) | C < ‖∑ i, z i^m‖} < L

/-- One finite difference removes any chosen frequency. -/
lemma cancel_term {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ) (w : ℂ → ℂ)
    (i : Fin n) (hi : i ∈ s) (m : ℕ) :
    (∑ j ∈ s.erase i, (w (z j)*(z j-z i)) * z j^m) =
      (∑ j ∈ s, w (z j)*z j^(m+1)) - z i * ∑ j ∈ s, w (z j)*z j^m := by
  rw [mul_sum,← sum_sub_distrib]
  rw [← add_sum_erase s _ hi]
  simp only [pow_succ]
  have e : w (z i)*(z i^m*z i) - z i*(w (z i)*z i^m) = 0 := by ring
  rw [e,zero_add]
  apply sum_congr rfl
  intros
  ring

/-- If a nonvanishing term grows, every late block with as many entries
as summands contains a large power sum. Repetitions are allowed. -/
theorem large_block {n : ℕ} (z : Fin n → ℂ) (a : Fin n) (ha : 1 < ‖z a‖)
    (s : Finset (Fin n)) (hs : a ∈ s) (w : ℂ → ℂ) (hw : w (z a) ≠ 0) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ j < s.card, C < ‖∑ i ∈ s, w (z i)*z i^(m+j)‖ := by
  induction s using Finset.strongInductionOn generalizing w C with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, z i = z a
    · let b : ℂ := s.card * w (z a)
      have hb : 0 < ‖b‖ := by
        have hpos := card_pos.mpr ⟨a,hs⟩
        exact norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hpos.ne') hw)
      obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (C / ‖b‖) ha
      refine ⟨M,fun m hm => ⟨0,card_pos.mpr ⟨a,hs⟩,?_⟩⟩
      have he : (∑ i ∈ s, w (z i)*z i^(m+0)) = b * z a^m := by
        calc
          _ = ∑ _i ∈ s, w (z a)*z a^m := sum_congr rfl fun i hi => by rw [all i hi,Nat.add_zero]
          _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc]
      rw [he,norm_mul,norm_pow,mul_comm]
      exact (div_lt_iff₀ hb).mp (hM.trans_le (pow_le_pow_right₀ ha.le hm))
    push Not at all
    obtain ⟨i,hi,diff⟩ := all
    have ne : a ≠ i := by rintro rfl; exact diff rfl
    obtain ⟨M,hM⟩ := ih (s.erase i) (erase_ssubset hi) (mem_erase.mpr ⟨ne,hs⟩)
      (fun x => w x*(x-z i)) (mul_ne_zero hw (sub_ne_zero.mpr diff.symm))
      (C + ‖z i‖*C)
    refine ⟨M,?_⟩
    intro m hm
    obtain ⟨j,hj,large⟩ := hM m hm
    rw [card_erase_of_mem hi] at hj
    rw [cancel_term s z w i hi (m+j)] at large
    by_contra! h
    have bound := norm_sub_le (∑ k ∈ s, w (z k)*z k^(m+j+1))
      (z i * ∑ k ∈ s, w (z k)*z k^(m+j))
    rw [norm_mul,Nat.add_assoc m j 1] at bound
    have u := bound.trans (add_le_add (h (j+1) (by omega))
      (mul_le_mul_of_nonneg_left (h j (by omega)) (norm_nonneg _)))
    rw [Nat.add_assoc m j 1] at large
    exact large.not_ge u

lemma half_card {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1) :
    #{i | 1 < ‖z i‖} ≤ n/2 := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  have dis : Disjoint s (s.image σ) := by
    apply disjoint_left.mpr
    intro i hi him
    obtain ⟨k,hk,rfl⟩ := mem_image.mp him
    have u : 1 < ‖z k‖ := (mem_filter.mp hk).2
    have v : 1 < ‖z (σ k)‖ := (mem_filter.mp hi).2
    exact (ne_of_gt (one_lt_mul_of_lt_of_le u v.le)) (h k)
  have card : (s ∪ s.image σ).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (s ∪ s.image σ)
  rw [card_union_of_disjoint dis,card_image_of_injective _ σ.injective] at card
  change s.card ≤ n/2
  omega

/-- All nonexpanding terms combined cost at most their number. -/
lemma trace_correction {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    ‖∑ i ∈ univ.filter (fun i => 1 < ‖z i‖), z i^m‖ ≤
      ‖∑ i, z i^m‖ + n := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  have small : ‖∑ i ∈ sᶜ, z i^m‖ ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ i ∈ sᶜ, ‖z i^m‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ sᶜ, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        have u : ‖z i‖ ≤ 1 := le_of_not_gt fun g =>
          (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,g⟩)
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) u
      _ ≤ n := by
        simpa using (show ((sᶜ.card : ℕ) : ℝ) ≤ (n : ℝ) by
          exact_mod_cast (card_le_univ sᶜ).trans_eq (Fintype.card_fin _))
  have eq : (∑ i ∈ s, z i^m) = (∑ i, z i^m) - ∑ i ∈ sᶜ, z i^m :=
    eq_sub_of_add_eq (sum_add_sum_compl s _)
  change ‖∑ i ∈ s, z i^m‖ ≤ _
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl small)

theorem late_trace {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1) (a : Fin n) (ha : 1 < ‖z a‖) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ j < n/2, C < ‖∑ i, z i^(m+j)‖ := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  obtain ⟨M,late⟩ := large_block z a ha s (mem_filter.mpr ⟨mem_univ _,ha⟩)
    (fun _ => 1) one_ne_zero (C+n)
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨j,hj,g⟩ := late m hm
  simp only [one_mul] at g
  exact ⟨j,hj.trans_le (half_card z σ h),lt_of_add_lt_add_right
    (g.trans_le (trace_correction z (m+j)))⟩

/-- At least one event per block gives at least L events on L blocks.
This implication also covers block size zero. -/
lemma count_blocks (P : ℕ → Prop) [DecidablePred P] (d M : ℕ)
    (h : ∀ m ≥ M, ∃ j < d, P (m+j)) (L : ℕ) :
    L ≤ #{m ∈ Ico M (M+d*L) | P m} := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    let t := M+d*L
    obtain ⟨j,hj,hp⟩ := h t (Nat.le_add_right _ _)
    have non : t+j ∉ (Ico M t).filter P := by simp
    have hs : insert (t+j) ((Ico M t).filter P) ⊆ (Ico M (M+d*(L+1))).filter P := by
      intro x hx
      rw [Nat.mul_succ,← Nat.add_assoc]
      change x ∈ (Ico M (t+d)).filter P
      rcases mem_insert.mp hx with e|e
      · rw [e]
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold t; omega,by omega⟩,hp⟩
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp e
        rw [mem_Ico] at h₁
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁.1,by omega⟩,h₂⟩
    have u := card_le_card hs
    rw [card_insert_of_notMem non] at u
    exact (Nat.succ_le_succ ih).trans u

theorem trace_test {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1)
    (sparse : ∃ C : ℝ, ∀ M : ℕ, ∃ L : ℕ,
      #{m ∈ Ico M (M+n/2*L) | C < ‖∑ i, z i^m‖} < L) :
    ∀ i, ‖z i‖ = 1 := by
  obtain ⟨C,hC⟩ := sparse
  have upper (i : Fin n) : ‖z i‖ ≤ 1 := by
    by_contra! hi
    obtain ⟨M,hM⟩ := late_trace z σ h i hi C
    obtain ⟨L,hL⟩ := hC M
    exact hL.not_ge (count_blocks (fun m => C < ‖∑ j, z j^m‖) (n/2) M hM L)
  intro i
  apply le_antisymm (upper i)
  calc
    1 = ‖z i‖ * ‖z (σ i)‖ := (h i).symm
    _ ≤ ‖z i‖ * 1 := mul_le_mul_of_nonneg_left (upper (σ i)) (norm_nonneg _)
    _ = _ := mul_one _

theorem main : H1 → H2 → OMA.R_wpc_generalized_ramanujan_R2.H2 := by
  intro h₁ h₂ K _ _ n hn ω φ hφ v c hc _ α hα
  obtain ⟨z,σ,f,pair⟩ := h₁ K n hn ω φ hφ v c hc
  have g := trace_test z σ pair (h₂ K n hn ω φ hφ v c hc z f)
  rw [f] at hα
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hα
  rw [sub_eq_zero.mp hi]
  exact g i

end OMA.R_wpc_generalized_ramanujan_R2_H2_R1
