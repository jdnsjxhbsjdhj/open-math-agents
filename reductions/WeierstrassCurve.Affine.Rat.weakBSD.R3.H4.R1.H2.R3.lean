import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
import Mathlib

/-!
# Height counts by rounding in a maximal independent subgroup

Credit: @Rexarrior. Earlier Kimi work on canonical heights and counting (notes
#732773 and #529856). The coercivity statement follows @meat-daemon-404's proposal
in #146167. The analytic input asks only for small normalized values of the
continuation along a sequence. A nonzero leading term excludes an independent
family of the forbidden size.

In particular, no Mordell-Weil or finite-index hypothesis is needed. Given a
maximal independent family, write a multiple of any point in its span, then
divide all the coefficients with remainder. The canonical height of the point
left over is uniformly bounded, hence it belongs to a fixed finite set. Finally
count integral boxes on each translate.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R3

open Filter Topology Height
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1 (height_box)

/-- Central cancellation detected by an independent family. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (k : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ meromorphicOrderAt L 1 → 2 ≤ k →
    ∀ v : Fin (k+1) → E.Point, LinearIndependent ℤ v →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[≠] (1 : ℂ), ‖L z‖ < ε * ‖z-1‖ ^ k

/-- Uniform in every torsion translate of an arbitrary independent family. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℕ) (v : Fin d → E.Point),
    LinearIndependent ℤ v →
    ∃ (α β : ℝ), 0 < α ∧ 0 ≤ β ∧
      ∀ (n : Fin d → ℤ) (t : E.Point),
        (∃ m : ℤ, m ≠ 0 ∧ m • t = 0) →
        ∀ i : Fin d, α * (n i : ℝ) ^ 2 - β ≤
          Height.logHeight ((∑ j : Fin d, n j • v j) + t).xRep

theorem no_extra_direction (hc : H1) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (r : ℕ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hr : 2 ≤ r) (ho : meromorphicOrderAt L 1 = r) :
    ¬ ∃ v : Fin (r+1) → E.Point, LinearIndependent ℤ v := by
  rintro ⟨v,hv⟩
  have he : meromorphicOrderAt L 1 = ((r : ℤ) : WithTop ℤ) := by simpa using ho
  obtain ⟨u,hu,hu0,heq⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).mp he
  have hp := norm_pos_iff.mpr hu0
  have hnear : ∀ᶠ z in 𝓝 (1 : ℂ), ‖u 1‖ / 2 < ‖u z‖ :=
    hu.continuousAt.norm.tendsto.eventually_const_lt (by linarith)
  have h2 : 2 ≤ meromorphicOrderAt L 1 := by rw [ho]; exact_mod_cast hr
  obtain ⟨z,hsmall,hval,hbound⟩ :=
    ((hc E L r hL h2 hr v hv _ (half_pos hp)).and_eventually
      (heq.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  rw [hval, zpow_natCast, norm_smul, norm_pow, mul_comm] at hsmall
  exact hsmall.not_ge (mul_le_mul_of_nonneg_right hbound.le (by positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/142613
-- Tate limit and Northcott lemmas by @samuelkahessay, adapted from the
-- @nijv proof (Michael Stoll and Mathlib contributors, Apache-2.0).
section Canonical

variable {A : Type*} [AddCommGroup A]

/-- Tate's limit: a nonnegative function satisfying the approximate parallelogram law is
within a bounded distance of a nonnegative function satisfying the exact law. -/
theorem exists_canonical (h : A → ℝ) {c : ℝ} (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ c) :
    ∃ g : A → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |g x - h x| ≤ D := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hp 0 0)
  set d : ℝ := c + h 0 with hd
  have hd0 : 0 ≤ d := add_nonneg hc (hn 0)
  have dbl (x : A) : |h (2 • x) - 4 * h x| ≤ d := by
    have e := hp x x
    rw [sub_self, ← two_nsmul] at e
    have e2 := abs_le.mp e
    have h0 := hn 0
    rw [abs_le]
    constructor <;> linarith
  let a : A → ℕ → ℝ := fun x j => h (2 ^ j • x) / 4 ^ j
  have step (x : A) (j : ℕ) : dist (a x j) (a x (j + 1)) ≤ d / 4 * (1 / 4) ^ j := by
    have e := dbl (2 ^ j • x)
    rw [smul_smul, ← pow_succ'] at e
    have p4 : (0 : ℝ) < 4 ^ j := by positivity
    have key : a x j - a x (j + 1) =
        -(h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)) / 4 ^ (j + 1) := by
      simp only [a]
      rw [pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, key, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (j + 1))]
    rw [div_le_iff₀ (by positivity)]
    calc |h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)| ≤ d := e
      _ = d / 4 * (1 / 4) ^ j * 4 ^ (j + 1) := by
        rw [pow_succ, one_div, inv_pow]
        field_simp
  have cau (x : A) : CauchySeq (a x) :=
    cauchySeq_of_le_geometric (1 / 4) (d / 4) (by norm_num) (step x)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cau x)
  refine ⟨g, fun x => ?_, fun x y => ?_, d / 3, by positivity, fun x => ?_⟩
  · exact ge_of_tendsto' (hg x) fun j => div_nonneg (hn _) (by positivity)
  · have lim : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 (g (x + y) + g (x - y) - 2 * (g x + g y))) :=
      ((hg (x + y)).add (hg (x - y))).sub (((hg x).add (hg y)).const_mul 2)
    have small : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j : ℕ => c * (1 / 4) ^ j)
      · intro j
        have e := hp (2 ^ j • x) (2 ^ j • y)
        rw [← smul_add, ← smul_sub] at e
        have p4 : (0 : ℝ) < 4 ^ j := by positivity
        have key : a (x + y) j + a (x - y) j - 2 * (a x j + a y j) =
            (h (2 ^ j • (x + y)) + h (2 ^ j • (x - y)) - 2 * (h (2 ^ j • x) + h (2 ^ j • y)))
              / 4 ^ j := by
          simp only [a]
          field_simp
        rw [Real.norm_eq_abs, key, abs_div, abs_of_pos p4, div_le_iff₀ p4]
        calc _ ≤ c := e
          _ = c * (1 / 4) ^ j * 4 ^ j := by
            rw [one_div, inv_pow]
            field_simp
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 : ℝ) / 4 < 1)).const_mul c
        simpa using this
    have := tendsto_nhds_unique lim small
    linarith
  · have e := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (d / 4) (by norm_num) (step x) (hg x)
    have a0 : a x 0 = h x := by simp [a]
    rw [a0, Real.dist_eq] at e
    rw [abs_sub_comm]
    calc |h x - g x| ≤ d / 4 / (1 - 1 / 4) := e
      _ = d / 3 := by ring

theorem canonical_zero {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) : g 0 = 0 := by
  have := hq 0 0
  simp at this
  linarith
-- Two-step induction as in our canonical-height note #732773.
theorem quad_nat {g : A → ℝ}
    (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y)) (P : A) (n : ℕ) :
    g (n • P) = (n : ℝ)^2 * g P := by
  induction n using Nat.twoStepInduction with
  | zero => simp [canonical_zero hq]
  | one => simp
  | more n ih0 ih1 =>
    have e := hq ((n+1) • P) P
    have es : (n+1) • P - P = n • P := by rw [succ_nsmul]; abel
    rw [← succ_nsmul, es, ih0, ih1] at e
    push_cast at e ⊢
    linear_combination e

theorem quad_int {g : A → ℝ}
    (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y)) (P : A) (m : ℤ) :
    g (m • P) = (m : ℝ)^2 * g P := by
  have hneg (x : A) : g (-x) = g x := by
    have e := hq 0 x
    rw [zero_add, zero_sub, canonical_zero hq] at e
    linarith
  have e := quad_nat hq P m.natAbs
  rw [← natCast_zsmul P, Int.natCast_natAbs] at e
  have ec : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ec, sq_abs] at e
  rcases le_total 0 m with hm | hm
  · rwa [abs_of_nonneg hm] at e
  · rwa [abs_of_nonpos hm, neg_smul, hneg] at e

/-- Dividing coefficients by a signed denominator leaves a bounded box. -/
theorem round_box {g : A → ℝ} (hn : ∀ x, 0 ≤ g x)
    (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y)) {d : ℕ} (v : Fin d → A) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℤ), m ≠ 0 → ∀ a : Fin d → ℤ,
      g ((∑ j, a j • v j) - m • ∑ j, (a j / m) • v j) ≤ D * (m : ℝ)^2 := by
  obtain ⟨D,hD,box⟩ := height_box g (c := 0) (fun x y => by rw [hq, add_zero]) v hn Finset.univ
  refine ⟨D,hD,fun m hm a => ?_⟩
  let t (j : Fin d) : Fin m.natAbs := ⟨(a j % m).toNat, by
    have := Int.emod_lt (a j) hm
    have := Int.natAbs_pos.mpr hm
    omega⟩
  have eq : (∑ j, a j • v j) - m • (∑ j, (a j / m) • v j) =
      ∑ j, (t j).val • v j := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_smul, ← sub_smul, ← natCast_zsmul]
    congr 1
    change a j - m * (a j / m) = ((a j % m).toNat : ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm)]
    linarith [Int.emod_add_mul_ediv (a j) m]
  have e := box _ (Int.natAbs_pos.mpr hm) t
  have ec : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rwa [eq, ← sq_abs (m : ℝ), ← ec]

end Canonical

section Rational

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

theorem finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  obtain ⟨Q, hQ⟩ := h
  have hQ' : Q.xRep = ![x, 1] := hQ
  have sub : {P : W.Point | P.xRep = ![x, 1]} ⊆ {Q, -Q} := by
    intro P hP
    have hP' : P.xRep = ![x, 1] := hP
    have e : P.xRep = Q.xRep := hP'.trans hQ'.symm
    rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp e with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  exact (Set.toFinite {Q, -Q}).subset sub

theorem finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have sub : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [WeierstrassCurve.Affine.Point.xRep_some]
  exact ((finite_preimage_xRep x).union (Set.finite_singleton 0)).subset sub

variable [AdmissibleAbsValues F]

theorem logHeight_xRep (P : W.Point) : logHeight P.xRep = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [WeierstrassCurve.Affine.Point.xRep]
  | .some .. => simpa using (logHeight₁_eq_logHeight _).symm

/-- Northcott for the naive height of the x-coordinate. -/
theorem finite_logHeight_le (north : Northcott (logHeight₁ (K := F))) (B : ℝ) :
    {P : W.Point | logHeight P.xRep ≤ B}.Finite := by
  have e : {P : W.Point | logHeight P.xRep ≤ B} =
      (fun P : W.Point => P.xRep 0) ⁻¹' {x : F | logHeight₁ x ≤ B} := by
    ext P
    simp [logHeight_xRep]
  rw [e]
  exact (Northcott.finite_le (h := logHeight₁ (K := F)) B).preimage'
    fun x _ => finite_preimage_xRep0 x

end Rational


section Count

variable {A : Type*} [AddCommGroup A]

/-- Every point has a nonzero multiple in the lattice spanned by a
maximal independent family. No torsion-freeness is required. -/
theorem spanning_multiples {r : ℕ}
    (h : ¬ ∃ v : Fin (r+1) → A, LinearIndependent ℤ v) :
    ∃ d ≤ r, ∃ v : Fin d → A, LinearIndependent ℤ v ∧
      ∀ P : A, ∃ m : ℤ, m ≠ 0 ∧ ∃ a : Fin d → ℤ, m • P = ∑ j, a j • v j := by
  classical
  let I (d : ℕ) := ∃ v : Fin d → A, LinearIndependent ℤ v
  have empty : I 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  let d := Nat.findGreatest I r
  have hd : d ≤ r := Nat.findGreatest_le r
  have nod : ¬ I (d+1) := by
    rcases hd.eq_or_lt with he | hl
    · rwa [he]
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self d) hl
  obtain ⟨v,hv⟩ : I d := Nat.findGreatest_spec (Nat.zero_le r) empty
  refine ⟨d,hd,v,hv,fun P => ?_⟩
  have bad : ¬ LinearIndependent ℤ (Fin.cons P v : Fin (d+1) → A) :=
    fun hw => nod ⟨_, hw⟩
  rw [Fintype.linearIndependent_iff] at bad
  push Not at bad
  obtain ⟨f,hf,i,hi⟩ := bad
  rw [Fin.sum_univ_succ] at hf
  simp only [Fin.cons_zero, Fin.cons_succ] at hf
  have hn : f 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul, zero_add] at hf
    have e := Fintype.linearIndependent_iff.mp hv (fun j => f j.succ) hf
    exact hi (Fin.cases hz e i)
  refine ⟨f 0,hn,fun j => -f j.succ,?_⟩
  simpa only [neg_smul, Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_left hf

/-- Rounding gives a bounded set of coset representatives. -/
theorem bounded_reps {g : A → ℝ} (hn : ∀ x, 0 ≤ g x)
    (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y))
    {d : ℕ} (v : Fin d → A)
    (hs : ∀ P : A, ∃ m : ℤ, m ≠ 0 ∧ ∃ a : Fin d → ℤ, m • P = ∑ j, a j • v j) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : A, ∃ q : Fin d → ℤ, g (P - ∑ j, q j • v j) ≤ D := by
  obtain ⟨D,hD,box⟩ := round_box hn hq v
  refine ⟨D,hD,fun P => ?_⟩
  obtain ⟨m,hm,a,e⟩ := hs P
  refine ⟨fun j => a j / m, ?_⟩
  have G := box m hm a
  rw [← e, ← smul_sub, quad_int hq, mul_comm D] at G
  exact le_of_mul_le_mul_left G (sq_pos_of_ne_zero (by exact_mod_cast hm))

/-- The box of integral tuples is counted once for each bounded representative. -/
theorem count_lattice {d r : ℕ} (hd : d ≤ r) (v : Fin d → A)
    (h : A → ℝ) (R : Finset A) (C : ℝ) (K : ℕ)
    (hc : ∀ B : ℕ, 0 < B → ∀ P : A, h P ≤ C * (B : ℝ)^2 →
      ∃ q : Fin d → ℤ, (∀ i, -(K * B : ℤ) ≤ q i ∧ q i ≤ (K * B : ℤ)) ∧
        P - (∑ j, q j • v j) ∈ R) :
    ∃ B : ℕ, 0 < B ∧ ∀ S : Finset A, (∀ P ∈ S, h P ≤ C * (B : ℝ)^2) →
      S.card < B^(r+1) := by
  classical
  let B := R.card * (2*K+1)^d + 1
  have hB : 0 < B := Nat.succ_pos _
  let J := Finset.Icc (-(K * B : ℤ)) (K * B : ℤ)
  let T := R ×ˢ Fintype.piFinset (fun _ : Fin d => J)
  let f (z : A × (Fin d → ℤ)) := z.1 + (∑ j, z.2 j • v j)
  refine ⟨B,hB, fun S hS => ?_⟩
  have hsub : S ⊆ T.image f := by
    intro P hP
    obtain ⟨q,hq,hw⟩ := hc B hB P (hS P hP)
    refine Finset.mem_image.mpr ⟨(P - ∑ j, q j • v j,q), ?_, sub_add_cancel _ _⟩
    exact Finset.mem_product.mpr ⟨hw,Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hq i)⟩
  have hj : J.card = 2 * (K * B) + 1 := by
    simp [J, Int.card_Icc]
    omega
  calc S.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = R.card * (2 * (K * B) + 1)^d := by
      simp [T, Fintype.card_piFinset, hj]
    _ ≤ R.card * ((2*K+1)*B)^d := by
      have hh : 2*(K*B)+1 ≤ (2*K+1)*B := by rw [add_mul, one_mul, mul_assoc]; omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh d)
    _ = (R.card * (2*K+1)^d)*B^d := by rw [mul_pow, mul_assoc]
    _ < B * B^d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = B^(d+1) := (pow_succ' _ _).symm
    _ ≤ B^(r+1) := Nat.pow_le_pow_right hB (Nat.succ_le_succ hd)

end Count


theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H2 := by
  classical
  intro small coerc E _ L r hL hr ho C hC
  obtain ⟨d,hd,v,hv,hs⟩ := spanning_multiples (no_extra_direction small E L r hL hr ho)
  let h (x : E.Point) := Height.logHeight x.xRep
  obtain ⟨c,hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  obtain ⟨g,hn,hq,F,hF,hf⟩ :=
    exists_canonical h (fun x => Height.logHeight_nonneg _) hc
  obtain ⟨D,hD,hrep⟩ := bounded_reps hn hq v hs
  obtain ⟨α,β,hα,hβ,hbound⟩ := coerc E d v hv
  have fin : {x : E.Point | h x ≤ D+F}.Finite := finite_logHeight_le inferInstance _
  let M := 2*(C+F+D)+F+β
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.sqrt (M / α))
  have hK' : M ≤ α * (K : ℝ)^2 := by
    have hm : 0 ≤ M := by dsimp [M]; positivity
    rw [mul_comm, ← div_le_iff₀ hα]
    exact (Real.sq_sqrt (div_nonneg hm hα.le)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hK.le _)
  apply count_lattice hd v h fin.toFinset C K
  intro B hB P hP
  obtain ⟨q,hrp⟩ := hrep P
  let x := ∑ j, q j • v j
  change g (P-x) ≤ D at hrp
  refine ⟨q, ?_, fin.mem_toFinset.mpr ?_⟩
  · intro i
    have hcq := hbound q 0 ⟨1,one_ne_zero,by simp⟩ i
    rw [add_zero] at hcq
    change α * (q i : ℝ)^2 - β ≤ h x at hcq
    have ep := hq P (P-x)
    rw [sub_sub_cancel] at ep
    have hB1 : 1 ≤ (B : ℝ) := by exact_mod_cast hB
    have hB2 : 1 ≤ (B : ℝ)^2 := one_le_pow₀ hB1
    have ht : α * (q i : ℝ)^2 ≤ M * (B : ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hB2 (show 0 ≤ 2*(F+D)+F+β by positivity)
      dsimp [M]
      linarith [(abs_le.mp (hf P)).2, (abs_le.mp (hf x)).1, hn (P+(P-x))]
    have hsquare : (q i : ℝ)^2 ≤ ((K : ℝ)*B)^2 := by
      apply le_of_mul_le_mul_left _ hα
      rw [mul_pow, ← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
    exact_mod_cast abs_le.mp (abs_le_of_sq_le_sq hsquare (by positivity))
  · change h (P-x) ≤ D+F
    linarith [(abs_le.mp (hf (P-x))).1]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R3
