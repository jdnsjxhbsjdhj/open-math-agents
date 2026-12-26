import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1

-- Reduction Green68.green_68.variants.bounded_intersection.R2.H2.R1.H1.R1 of step Green68.green_68.variants.bounded_intersection.R2.H2.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Reduction to caps with few coincidences under polynomial maps

Source: Ben Green, 100 open problems, comments on Problem 68, p. 33.
The incomplete orbit condition comes from the preceding reductions.

We can impose a quantitative condition for all injective polynomial
maps of the plane of degree up to the fourth root of p. Count points
of U mapped to distinct points of U. For every such map at most the
fraction η is allowed. The target for this restricted class is at most
η² p exceptions. The degree bound d is transferred unchanged.

Indeed if each polynomial of degree ≤ d misses more than ε p points,
set η = min(ε/160, 1/2) and retain points with probability q = η/40.
With positive probability the subset retains more than q/4 of every
set of exceptions. Simultaneously every low degree injection moves
fewer than 9q² times the original size to another point in the subset.
The number of tests is subexponential in p. The argument works even
without the original incomplete orbit restriction.

H1 is the finite sampling lemma, proved separately. H2 is the
remaining restricted inverse problem.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H1_R1

namespace Flexible
noncomputable section
open Green68 Real Finset Filter MvPolynomial
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

lemma box (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∃ C : Finset (MvPolynomial (Fin 2) (ZMod p)), C.card ≤ p^((r+1)^2) ∧
      ∀ P : MvPolynomial (Fin 2) (ZMod p), P.totalDegree ≤ r → P ∈ C := by
  let T := {P : MvPolynomial (Fin 2) (ZMod p) // P.totalDegree ≤ r}
  let I := Fin (r+1) × Fin (r+1)
  let f : I → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 i.1.val + Finsupp.single 1 i.2.val
  let g : T → I → ZMod p := fun h i => coeff (f i) h.val
  have hi : Function.Injective g := by
    intro P Q e
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    by_cases h : m 0 + m 1 ≤ r
    · let i : I := (⟨m 0,by omega⟩,⟨m 1,by omega⟩)
      have he : f i = m := by
        ext k
        fin_cases k <;> simp [f,i]
      rw [← he]
      exact congrFun e i
    have hz (F : T) : coeff m F.val = 0 := by
      apply notMem_support_iff.mp
      intro hm
      apply h
      have hx := (le_totalDegree hm).trans F.property
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
    rw [hz P,hz Q]
  let _ : Fintype T := Fintype.ofInjective g hi
  refine ⟨univ.image (fun a : T => a.val),?_,fun P hP => mem_image.mpr
    ⟨⟨P,hP⟩,mem_univ _,rfl⟩⟩
  apply card_image_le.trans
  rw [card_univ]
  apply (Fintype.card_le_of_injective g hi).trans
  rw [Fintype.card_fun,ZMod.card]
  simp [I,sq]

lemma size_comparison (p : ℕ) :
    p.sqrt.sqrt^4 ≤ p ∧ p < (p.sqrt.sqrt+1)^4 := by
  constructor
  · calc
      _ = (p.sqrt.sqrt*p.sqrt.sqrt)*(p.sqrt.sqrt*p.sqrt.sqrt) := by ring
      _ ≤ p.sqrt*p.sqrt := Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)
      _ ≤ p := Nat.sqrt_le _
  calc
    _ < (p.sqrt+1)*(p.sqrt+1) := Nat.lt_succ_sqrt _
    _ ≤ ((p.sqrt.sqrt+1)^2)*((p.sqrt.sqrt+1)^2) :=
      Nat.mul_le_mul (Nat.lt_succ_sqrt' _) (Nat.lt_succ_sqrt' _)
    _ = _ := by ring

end
end Flexible

namespace Flexible
noncomputable section
open Green68 Real Finset Filter MvPolynomial
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

lemma subexponential (d : ℕ) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      let r := p.sqrt.sqrt
      let C := p^((r+1)^2)
      d ≤ r ∧ ∀ i j : ℕ, i ≤ C → j ≤ C*C →
        (i + (j:ℝ)) * exp (-(ε*p*(q^2/4))) < 1 := by
  let c := ε*(q^2/4)
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (33/c)
  refine ⟨(n+d+1)^4,fun p h => ?_⟩
  let r := p.sqrt.sqrt
  obtain ⟨hl,hu⟩ := size_comparison p
  have hnr : n+d+1 ≤ r := by
    by_contra! he
    exact (h.trans_lt hu).not_ge (Nat.pow_le_pow_left he 4)
  have hr : 1 ≤ r := by omega
  have hp : 1 ≤ p := (by simpa using Nat.pow_le_pow_left hr 4 : 1 ≤ r^4).trans hl
  let C := p^((r+1)^2)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp0 : (0:ℝ) < p := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hlog : log p ≤ 4*r := by
    have hlt : (p:ℝ) < ((r:ℝ)+1)^4 := by exact_mod_cast hu
    apply (log_le_log hp0 hlt.le).trans
    rw [log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show 0 < (r:ℝ)+1 by positivity)]
  have hCl : log C ≤ 16*(r:ℝ)^3 := by
    unfold C
    rw [Nat.cast_pow,log_pow]
    push_cast
    calc
      _ ≤ ((r:ℝ)+1)^2 * (4*r) := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
      _ ≤ (2*(r:ℝ))^2 * (4*r) := by gcongr;linarith
      _ = _ := by ring
  have hC : 0 < C := Nat.pow_pos (by omega)
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hmain : 2*(C:ℝ)*C < exp (ε*p*(q^2/4)) := by
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) hC'.ne',
      log_mul (by norm_num) hC'.ne']
    have hrc : 33 < c*r := by
      rw [mul_comm,← div_lt_iff₀ hc]
      exact hn.trans_le (Nat.cast_le.mpr (by omega))
    calc
      _ ≤ 1+32*(r:ℝ)^3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 33*(r:ℝ)^3 := by linarith [one_le_pow₀ hr' (n := 3)]
      _ < (c*r)*(r:ℝ)^3 := mul_lt_mul_of_pos_right hrc (by positivity)
      _ = c*(r:ℝ)^4 := by ring
      _ ≤ c*p := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hc.le
      _ = _ := by unfold c;ring
  refine ⟨by omega,fun i j hi hj => ?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  apply lt_of_le_of_lt _ hmain
  have hi' : (i:ℝ) ≤ (C:ℝ)*C := by exact_mod_cast hi.trans (Nat.le_mul_of_pos_right _ hC)
  have hj' : (j:ℝ) ≤ (C:ℝ)*C := by exact_mod_cast hj
  linarith

end
end Flexible


open Green68 MvPolynomial Real Finset
open scoped Classical

/-- Finite simultaneous sampling for a family of large sets and a family of injections. -/
def H1 : Prop :=
  ∀ {α : Type} [DecidableEq α] {ι κ : Type} (A : Finset α) (I : Finset ι) (J : Finset κ)
    (B : ι → Finset α) (f : κ → α → α) (m q : ℝ), 0 < q → q < 1 → m ≤ A.card →
    (∀ i ∈ I, B i ⊆ A ∧ m ≤ (B i).card) →
    (∀ j ∈ J, Function.Injective (f j)) →
    (I.card + (J.card : ℝ)) * exp (-(m*(q^2/4))) < 1 →
    ∃ U ⊆ A, (∀ i ∈ I, (B i).card*(q/4) < (↑(U ∩ B i).card:ℝ)) ∧
      ∀ j ∈ J, ((U.filter fun x => f j x ∈ U ∧ f j x ≠ x).card:ℝ) < A.card*(9*q^2)

/-- The inverse problem with a quantitative restriction on coincidences under
every injective polynomial map of degree up to the fourth root of the field size. -/
def H2 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ d : ℕ, ∀ η : ℝ, 0 < η → η < 1 →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ U : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k U →
      η^2*p < (U.card:ℝ) →
      (∀ P Q : MvPolynomial (Fin 2) (ZMod p), P.totalDegree ≤ p.sqrt.sqrt →
        Q.totalDegree ≤ p.sqrt.sqrt →
        let f := fun x => ![eval x P,eval x Q]
        Function.Injective f →
        ((U.filter fun x => f x ∈ U ∧ f x ≠ x).card:ℝ) ≤ η*U.card) →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
        (numOffCurve F U:ℝ) ≤ η^2*p

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1.H1 := by
  intro sample inverse k hk
  obtain ⟨d,hd⟩ := inverse k hk
  refine ⟨d,fun ε hε => ?_⟩
  let η := min (ε/160) (1/2)
  have hη : 0 < η := by unfold η;positivity
  have hη' : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let q := η/40
  have hq : 0 < q := by unfold q;positivity
  obtain ⟨p₀,hp₀⟩ := hd η hη hη'
  obtain ⟨N,hN⟩ := Flexible.subexponential d hε hq
  refine ⟨max p₀ N,?_⟩
  intro p hp h A hA _
  obtain ⟨hl,hu⟩ := max_le_iff.mp h
  obtain ⟨hr,hsmall⟩ := hN p hu
  obtain ⟨C,hC,hbox⟩ := Flexible.box p p.sqrt.sqrt
  let I := C.filter fun P => P ≠ 0 ∧ P.totalDegree ≤ d
  let f := fun a : MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p) =>
    fun x => ![eval x a.1,eval x a.2]
  let J := (C ×ˢ C).filter fun a => Function.Injective (f a)
  let B := fun P : MvPolynomial (Fin 2) (ZMod p) => A.filter fun x => eval x P ≠ 0
  by_contra! hbad
  have hB (P) (hP : P ∈ I) : B P ⊆ A ∧ ε*p ≤ ((B P).card:ℝ) := by
    obtain ⟨_,hn,hd'⟩ := mem_filter.mp hP
    exact ⟨filter_subset _ _,(hbad P hn hd').le⟩
  have h1 : (1 : MvPolynomial (Fin 2) (ZMod p)) ∈ I :=
    mem_filter.mpr ⟨hbox _ (by simp),one_ne_zero,by simp⟩
  have h1' : B 1 = A := by simp [B]
  have hmass : ε*p ≤ (A.card:ℝ) := by simpa only [h1'] using (hB 1 h1).2
  have hJ : J.card ≤ C.card*C.card := (card_filter_le _ _).trans_eq (card_product _ _)
  obtain ⟨U,hU,hs,hf⟩ := sample A I J B f (ε*p) q hq (by unfold q;linarith)
    hmass hB (fun _ ha => (mem_filter.mp ha).2)
    (hsmall I.card J.card ((card_filter_le _ _).trans hC)
      (hJ.trans (Nat.mul_le_mul hC hC)))
  have hu' : (A.card:ℝ)*(q/4) < (U.card:ℝ) := by
    have hu := hs 1 h1
    rwa [h1',inter_eq_left.mpr hU] at hu
  have he : η^2*p ≤ ε*p*(q/4) := by
    have hle : η ≤ ε/160 := min_le_left _ _
    unfold q
    linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le (Nat.cast_nonneg p))]
  obtain ⟨F,hF,hdeg,hoff⟩ := hp₀ p hl U (fun T ht => hA T (ht.trans hU))
    (he.trans_lt ((mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ q/4)).trans_lt hu'))
    (by
      intro P Q hP hQ g hg
      have hj : (P,Q) ∈ J := mem_filter.mpr ⟨mem_product.mpr ⟨hbox P hP,hbox Q hQ⟩,hg⟩
      apply (hf _ hj).le.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left hu'.le hη.le)
      unfold q
      linarith [mul_nonneg (Nat.cast_nonneg A.card : 0 ≤ (A.card:ℝ)) (sq_nonneg η)])
  have hi : F ∈ I := mem_filter.mpr ⟨hbox F (hdeg.trans hr),hF,hdeg⟩
  have hcard : numOffCurve F U = (U ∩ B F).card := by
    rw [numOffCurve]
    congr 1
    ext x
    simp only [B,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,hU h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [hcard] at hoff
  exact (hs F hi).not_ge (hoff.trans (he.trans
    (mul_le_mul_of_nonneg_right (hB F hi).2 (by positivity))))

end OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H1_R1

