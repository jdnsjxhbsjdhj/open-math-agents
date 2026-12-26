import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1

-- Reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H4.R2 of step PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H4
-- Credit: @erubboli

/-!
A Baire reduction of the sharp lower bound. For each dimension, look for
an affine family of tuples of polynomials Fᵢ+tGᵢ. The tests below concern
one finite monomial support at a time. The parameter and the finite set of
real evaluation points may change with the support and the open set.

This is enough: coefficient arrays of bounded norm, with the denominator
norm bounded away from zero, form a compact set. Consequently their exact
representation locus is closed. Countably many supports and bounds can be
avoided simultaneously by a single parameter. Clearing denominators then
excludes every representation by fewer than 2^n rational squares.

The finite tests themselves remain open, separated into the first unknown
dimension and higher dimensions. The conclusion is conditional, not an
assertion that the indicated polynomial families have been found.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R2

open MvPolynomial Set
open scoped nonZeroDivisors

/-- Three variables: eight input squares against seven rational squares. -/
def H1 : Prop := ∀ n : ℕ, n = 3 →
    ∃ F G : Fin (2^n) → MvPolynomial (Fin n) ℝ,
      ∀ S : Finset (Fin n →₀ ℕ), ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ∃ t ∈ U, ∃ X : Finset (Fin n → ℝ),
        ∀ a : Option (Fin (2^n-1)) → S → ℝ, a none ≠ 0 → ∃ x ∈ X,
          let L := fun j => ∑ e : S, a j e * e.val.prod (fun i k => x i ^ k)
          L none ^ 2 * (∑ i, (eval x (F i) + t * eval x (G i))^2) ≠
            ∑ i : Fin (2^n-1), L (some i) ^ 2

/-- The corresponding finite evaluation tests in higher dimensions. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    ∃ F G : Fin (2^n) → MvPolynomial (Fin n) ℝ,
      ∀ S : Finset (Fin n →₀ ℕ), ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ∃ t ∈ U, ∃ X : Finset (Fin n → ℝ),
        ∀ a : Option (Fin (2^n-1)) → S → ℝ, a none ≠ 0 → ∃ x ∈ X,
          let L := fun j => ∑ e : S, a j e * e.val.prod (fun i k => x i ^ k)
          L none ^ 2 * (∑ i, (eval x (F i) + t * eval x (G i))^2) ≠
            ∑ i : Fin (2^n-1), L (some i) ^ 2

/-- Bounded coefficients and a positive lower bound on the denominator
size allow projection along a compact set, even with infinitely many tests. -/
lemma closed_locus {E X : Type} [NormedAddCommGroup E] [ProperSpace E]
    (r : E → ℝ) (hr : Continuous r) (f : ℝ → E → X → ℝ)
    (hf : ∀ x, Continuous (fun p : ℝ × E => f p.1 p.2 x)) (B : ℕ) :
    IsClosed {t : ℝ | ∃ a : E, ‖a‖ ≤ (B:ℝ) ∧ 1 ≤ (B:ℝ) * r a ∧ ∀ x, f t a x = 0} := by
  let K := Metric.closedBall (0:E) (B:ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : Set (ℝ × K) := {p | 1 ≤ (B:ℝ) * r p.2.val} ∩
    ⋂ x, {p | f p.1 p.2.val x = 0}
  have hc : IsClosed A := by
    refine (isClosed_le continuous_const (continuous_const.mul (hr.comp
      (continuous_subtype_val.comp continuous_snd)))).inter (isClosed_iInter fun x => ?_)
    exact isClosed_eq ((hf x).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const
  have he : {t : ℝ | ∃ a : E, ‖a‖ ≤ (B:ℝ) ∧ 1 ≤ (B:ℝ) * r a ∧ ∀ x, f t a x = 0} =
      Prod.fst '' A := by
    ext t
    constructor
    · rintro ⟨a,ha,hr',heq⟩
      have h : a ∈ K := by simpa [K,Metric.mem_closedBall] using ha
      exact ⟨(t,⟨a,h⟩),⟨hr',mem_iInter.mpr fun x => heq x⟩,rfl⟩
    · rintro ⟨⟨t,a⟩,⟨hr',heq⟩,rfl⟩
      exact ⟨a.val,by simpa only [K,Metric.mem_closedBall,dist_zero_right] using a.property,hr',
        fun x => mem_iInter.mp heq x⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

lemma avoid_all {ι X : Type} [Countable ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, ProperSpace (E i)]
    (r : ∀ i, E i → ℝ) (hr : ∀ i, Continuous (r i)) (f : ∀ i, ℝ → E i → X → ℝ)
    (hf : ∀ i x, Continuous (fun p : ℝ × E i => f i p.1 p.2 x))
    (h : ∀ i, ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ∃ t ∈ U, ∀ a : E i, 0 < r i a → ∃ x, f i t a x ≠ 0) :
    ∃ t : ℝ, ∀ i, ∀ a : E i, 0 < r i a → ∃ x, f i t a x ≠ 0 := by
  let bad (j : ι × ℕ) := {t : ℝ | ∃ a : E j.1, ‖a‖ ≤ (j.2:ℝ) ∧
    1 ≤ (j.2:ℝ) * r j.1 a ∧ ∀ x, f j.1 t a x = 0}
  have closed (j : ι × ℕ) : IsClosed (bad j) := closed_locus _ (hr j.1) _ (hf j.1) _
  have dense (j : ι × ℕ) : Dense (bad j)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro U hu hne
    obtain ⟨t,ht,hgood⟩ := h j.1 U hu hne
    refine ⟨t,ht,?_⟩
    rintro ⟨a,_,hpos,he⟩
    obtain ⟨x,hx⟩ := hgood a (pos_of_mul_pos_right (zero_lt_one.trans_le hpos) (by positivity))
    exact hx (he x)
  obtain ⟨t,ht⟩ := (dense_iInter_of_isOpen (fun j => (closed j).isOpen_compl) dense).nonempty
  refine ⟨t,fun i a ha => ?_⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (max ‖a‖ (1/r i a))
  obtain ⟨hb,hc⟩ := max_lt_iff.mp hB
  by_contra! hall
  exact (mem_iInter.mp ht (i,B)) ⟨a,hb.le,((div_lt_iff₀ ha).mp hc).le,hall⟩

lemma eval_supported {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (S : Finset (Fin n →₀ ℕ))
    (h : P.support ⊆ S) (x : Fin n → ℝ) :
    eval x P = ∑ e : S, coeff e.val P * e.val.prod (fun i k => x i ^ k) := by
  have hsum : P = ∑ e ∈ S, monomial e (coeff e P) := by
    refine P.as_sum.trans (Finset.sum_subset h ?_)
    intro e _ he
    have hz : coeff e P = 0 := not_ne_iff.mp (mt mem_support_iff.mpr he)
    rw [hz,map_zero]
  calc
    _ = eval x (∑ e ∈ S, monomial e (coeff e P)) := congrArg (eval x) hsum
    _ = _ := by
      rw [map_sum]
      simp only [eval_monomial]
      exact (Finset.sum_coe_sort S (fun e => coeff e P * e.prod (fun i k => x i ^ k))).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0cc5f520889836f03c3a1e12a5f6a8082ea0bb60/reductions/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H4.R1.lean#L24-L37 (via LTS Wiki)
-- Credit: @Alewawa (clearing denominators).
private theorem clear_denominators {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {m : ℕ} {f : R}
    (hf : IsSumSqOfLength m (algebraMap R K f)) :
    ∃ d : R, d ≠ 0 ∧ IsSumSqOfLength m (d ^ 2 * f) := by
  classical
  obtain ⟨r, hr⟩ := hf
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ r
  choose g hg using hd
  simp only [Algebra.smul_def] at hg
  refine ⟨(d : R), nonZeroDivisors.coe_ne_zero d, g, ?_⟩
  apply IsFractionRing.injective R K
  simp only [map_mul, map_pow, map_sum, hg]
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lower_bound {n : ℕ} (F G : Fin (2^n) → MvPolynomial (Fin n) ℝ)
    (obstruct : ∀ S : Finset (Fin n →₀ ℕ), ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      ∃ t ∈ U, ∃ X : Finset (Fin n → ℝ),
        ∀ a : Option (Fin (2^n-1)) → S → ℝ, a none ≠ 0 → ∃ x ∈ X,
          let L := fun j => ∑ e : S, a j e * e.val.prod (fun i k => x i ^ k)
          L none ^ 2 * (∑ i, (eval x (F i) + t * eval x (G i))^2) ≠
            ∑ i : Fin (2^n-1), L (some i) ^ 2)
    (p : ℕ) (hp : p ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ)) : 2^n ≤ p := by
  classical
  let ι := Finset (Fin n →₀ ℕ)
  let E (S : ι) := Option (Fin (2^n-1)) → S → ℝ
  let r (S : ι) (a : E S) := ‖a none‖
  let L (S : ι) (a : E S) (x : Fin n → ℝ) (j : Option (Fin (2^n-1))) :=
    ∑ e : S, a j e * e.val.prod (fun i k => x i ^ k)
  let f (S : ι) (t : ℝ) (a : E S) (x : Fin n → ℝ) :=
    L S a x none ^ 2 * (∑ i, (eval x (F i) + t * eval x (G i))^2) -
      ∑ i : Fin (2^n-1), L S a x (some i) ^ 2
  have hr (S : ι) : Continuous (r S) := by unfold r; fun_prop
  have hf (S : ι) (x : Fin n → ℝ) : Continuous (fun q : ℝ × E S => f S q.1 q.2 x) := by
    unfold f L
    fun_prop
  have hd (S : ι) (U : Set ℝ) (hu : IsOpen U) (hne : U.Nonempty) :
      ∃ t ∈ U, ∀ a : E S, 0 < r S a → ∃ x, f S t a x ≠ 0 := by
    obtain ⟨t,ht,X,hX⟩ := obstruct S U hu hne
    refine ⟨t,ht,fun a ha => ?_⟩
    obtain ⟨x,_,hx⟩ := hX a (norm_pos_iff.mp ha)
    exact ⟨x,sub_ne_zero.mpr hx⟩
  obtain ⟨t,hgood⟩ := avoid_all E r hr f hf hd
  by_contra! hsmall
  let P := ∑ i, (F i + C t * G i)^2
  let φ := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hs : IsSumSqOfLength (2^n) (φ P) := by
    refine ⟨fun i => φ (F i + C t * G i),?_⟩
    simp only [P,map_sum,map_mul,sq]
  have hrep := (hp _ hs.isSumSq).of_le (show p ≤ 2^n-1 by omega)
  obtain ⟨d,hd0,g,hg⟩ := clear_denominators hrep
  let Q : Option (Fin (2^n-1)) → MvPolynomial (Fin n) ℝ := fun j => Option.elim j d g
  let S : ι := Finset.univ.biUnion fun j => (Q j).support
  have sub (j : Option (Fin (2^n-1))) : (Q j).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j => (Q j).support) (Finset.mem_univ j)
  let a : E S := fun j e => coeff e.val (Q j)
  have ha : a none ≠ 0 := by
    intro hz
    apply hd0
    ext e
    rw [coeff_zero]
    by_contra hn
    have hm : e ∈ S := sub none (mem_support_iff.mpr hn)
    exact hn (congrFun hz ⟨e,hm⟩)
  obtain ⟨x,hx⟩ := hgood S a (norm_pos_iff.mpr ha)
  have eq (j : Option (Fin (2^n-1))) : L S a x j = eval x (Q j) :=
    (eval_supported _ S (sub j) x).symm
  apply hx
  unfold f
  simp_rw [eq]
  apply sub_eq_zero.mpr
  have h := congrArg (eval x) hg
  simpa only [P,Q,Option.elim,map_mul,map_sum,map_pow,map_add,eval_C,sq] using h

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H4 := by
  intro h₁ h₂ n hn p hp
  rcases eq_or_lt_of_le hn with h|h
  · obtain ⟨F,G,hfg⟩ := h₁ n h.symm
    exact lower_bound F G hfg p hp
  · obtain ⟨F,G,hfg⟩ := h₂ n h
    exact lower_bound F G hfg p hp

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R2
