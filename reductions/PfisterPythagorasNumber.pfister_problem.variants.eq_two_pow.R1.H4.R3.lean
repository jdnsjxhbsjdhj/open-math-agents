import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1

/-!
# Pfister's lower bound via finite rational tests

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: O. Benoist, On Hilbert's 17th problem in low degree, Question 0.2.
https://arxiv.org/pdf/1602.07330#page=2

The two cases concern n = 3 and n ≥ 4. Fix a finite support T for r input
polynomials. For each coordinate degree l of a possible presentation,
choose a positive integer Q(l). At each finite depth L, find a rational
array X with entries in [-1,1] passing the tests at all l ≤ L. Its entries
are z/(b+1). It can change completely between depths.

At level l, S is the box [0,l]^n of exponents. Set q = Q(l). The grid Y
tests the normalized coefficients of a denominator and m = 2^n-1
numerators, in rows indexed by none and some i. These coefficients are
multiples of 1/q and at least one has absolute value 1. At some integral
sample t in [0,q]^n the residual must exceed the indicated margin.
Every test at fixed r,T,L,b and finite prefix of Q uses finite sets and
exact rational arithmetic. The unbounded search for the data remains open.

PfisterGrid.grid_iff proves the equivalence for arbitrary n and m.
From a schedule of successful tests take a convergent subsequence of X.
For each l the grid is fixed, so the limit retains the weak margin.
Rounding any exact normalized solution down to the grid changes the
residual by strictly less than that margin. Conversely, given a witness
with no short presentation, compactness of the unit sphere rules out
arbitrarily fine failing grids. Otherwise normalized approximate solutions
would converge along a subsequence to an identity on every natural tuple,
hence a polynomial identity. A zero denominator would force all rows
to vanish. Finally, the input can be rounded simultaneously for any
finite list of levels.

The earlier Baire reduction uses a single affine family and dense tests
in every open interval. No such family is assumed here.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R3

def H1 : Prop :=
  ∀ n : ℕ, n = 3 →
    let m := 2^n-1
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (Q : ℕ → ℕ),
    (∀ l, 0 < Q l) ∧ ∀ L : ℕ, ∃ (b : ℕ) (z : Fin r × ↥T → ℤ),
    (∀ i, |z i| ≤ (b:ℤ)+1) ∧ ∀ l ≤ L,
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      let q := Q l
      ∀ a : Option (Fin m) × ↥S → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j : ↥T => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let W := fun j : ↥S => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let X := fun i => (z i : ℚ) / ((b:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2|

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let m := 2^n-1
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (Q : ℕ → ℕ),
    (∀ l, 0 < Q l) ∧ ∀ L : ℕ, ∃ (b : ℕ) (z : Fin r × ↥T → ℤ),
    (∀ i, |z i| ≤ (b:ℤ)+1) ∧ ∀ l ≤ L,
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      let q := Q l
      ∀ a : Option (Fin m) × ↥S → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j : ↥T => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let W := fun j : ↥S => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let X := fun i => (z i : ℚ) / ((b:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2|

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

end
end GramSamples

/- # Formal deformations of real coefficients -/
namespace PfisterJets
noncomputable section
open PowerSeries Finset
variable {ι σ : Type} {m : ℕ}
open scoped Pointwise
open MvPolynomial

lemma clear_sos (f : MvPolynomial σ ℝ)
    (hs : IsSumSqOfLength m (algebraMap _ (MvRatFunc σ ℝ) f)) :
    ∃ (d : MvPolynomial σ ℝ) (p : Fin m → MvPolynomial σ ℝ),
      d ≠ 0 ∧ d^2*f = ∑ i, p i^2 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨d,p,hd,he⟩ := GramSamples.clear_denom x
  refine ⟨d,p,hd,?_⟩
  apply IsFractionRing.injective _ (MvRatFunc σ ℝ)
  rw [map_mul,map_pow,hx,map_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_pow,← he i,mul_pow,sq (x i)]

lemma sos_push {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} (h : IsSumSq a) : IsSumSq (φ a) := by
  induction h with
  | zero => rw [map_zero];exact IsSumSq.zero
  | sq_add x _ ih => rw [map_add,map_mul];exact IsSumSq.sq_add _ ih

end
end PfisterJets

namespace PfisterGrid
open Finset Filter Topology
noncomputable section
variable {n m r : ℕ} {ι α β : Type}
/-- Floor discretization on the closed unit interval. -/
lemma snap (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : |x| ≤ 1) :
    let a := ⌊x * q⌋
    |a| ≤ (q : ℤ) ∧ (|x| = 1 → |a| = (q : ℤ)) ∧
    |(a : ℝ) / q| ≤ 1 ∧ |x - (a : ℝ) / q| ≤ 1 / q := by
  intro a
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h : |x*(q:ℝ)| ≤ q := by
    rw [abs_mul,abs_of_pos hq']
    simpa using mul_le_mul_of_nonneg_right hx hq'.le
  have hneg : ⌊-(q:ℝ)⌋ = -(q:ℤ) := by
    rw [← Int.cast_natCast (R := ℝ),← Int.cast_neg,Int.floor_intCast]
  have ha : |a| ≤ (q:ℤ) := by
    apply abs_le.mpr
    constructor
    · have hh : ((-(q : ℤ) : ℤ) : ℝ) ≤ x * q := by
        push_cast;exact (abs_le.mp h).1
      simpa only [Int.floor_intCast,a] using Int.floor_mono hh
    · have hh := (Int.floor_le (x*q)).trans (abs_le.mp h).2
      exact_mod_cast hh
  refine ⟨ha,?_,?_,?_⟩
  · intro e
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with e|e <;>
      subst x <;> simp [a,hneg]
  · rw [abs_div,abs_of_pos hq',div_le_iff₀ hq',one_mul]
    exact_mod_cast ha
  rw [← mul_div_cancel_right₀ x hq'.ne',← sub_div,abs_div,abs_of_pos hq']
  apply div_le_div_of_nonneg_right _ hq'.le
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (x*q)]

lemma extract [Fintype ι] (v : ℕ → ι → ℝ) (hv : ∀ k i, |v k i| ≤ 1) :
    ∃ (x : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, |x i| ≤ 1) ∧ ∀ i, Tendsto (fun k => v (φ k) i) atTop (𝓝 (x i)) := by
  have h : IsCompact {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun i => isCompact_Icc
  obtain ⟨x,hx,φ,hφ,ht⟩ := h.tendsto_subseq (x := v) (fun k i => abs_le.mp (hv k i))
  exact ⟨x,φ,hφ,fun i => abs_le.mpr (hx i),tendsto_pi_nhds.mp ht⟩

lemma peak [Fintype ι] (v : ℕ → ι → ℝ) (x : ι → ℝ)
    (hp : ∀ k, ∃ i, |v k i| = 1)
    (hx : ∀ i, |x i| ≤ 1)
    (h : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (x i))) :
    ∃ i, |x i| = 1 := by
  by_contra! he
  have hh : ∀ᶠ k in atTop, ∀ i, |v k i| < 1 :=
    eventually_all.mpr fun i => (h i).abs.eventually_lt tendsto_const_nhds
      (lt_of_le_of_ne (hx i) (he i))
  obtain ⟨k,hk⟩ := hh.exists
  obtain ⟨i,hi⟩ := hp k
  exact (hk i).ne hi

lemma snap_seq (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ z : ℕ → ι → ℤ, (∀ k i, |z k i| ≤ ((k:ℤ)+1)) ∧
      ∀ i, Tendsto (fun k => (z k i : ℝ) / (k+1:ℝ)) atTop (𝓝 (x i)) := by
  let z := fun k : ℕ => fun i => ⌊x i * (↑(k+1):ℝ)⌋
  have H (k : ℕ) (i) := snap (k+1) (by omega) _ (hx i)
  refine ⟨z,fun k i => by simpa [z] using (H k i).1,?_⟩
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => dist_nonneg) ?_
  intro k
  dsimp only
  rw [dist_comm,Real.dist_eq]
  simpa [z] using (H k i).2.2.2

/-- A system with no common zero on the unit sphere eventually separates
all points on a single finite grid. The same grid and margin work under
any converging perturbation of the input. -/
lemma finite_separation [Fintype ι] (x : α → ℝ) (u : ℕ → α → ℝ)
    (hx : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)))
    (F : (α → ℝ) → (ι → ℝ) → (Fin n → ℕ) → ℝ)
    (C : (Fin n → ℕ) → ℝ)
    (hc : ∀ t, Continuous (fun p : (α → ℝ) × (ι → ℝ) => F p.1 p.2 t))
    (h : ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t, 0 < F x y t) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ k in atTop,
      ∀ a : ι → ℤ, (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          C t / q < F (u k) (fun i => (a i : ℝ) / q) t := by
  classical
  by_contra he
  have bad (j : ℕ) : ∃ k : ℕ, j ≤ k ∧
      ∃ a : ι → ℤ, (∀ i, |a i| ≤ ((j+1:ℕ):ℤ)) ∧ (∃ i, |a i| = ((j+1:ℕ):ℤ)) ∧
        ∀ t : Fin n → ℕ, (∀ i, t i ≤ j+1) →
          F (u k) (fun i => (a i : ℝ) / ((j+1:ℕ):ℝ)) t ≤ C t / ((j+1:ℕ):ℝ) := by
    rw [not_exists] at he
    have hn := not_and.mp (he (j+1)) (Nat.succ_pos _)
    obtain ⟨k,hk,H⟩ := frequently_atTop.mp (not_eventually.mp hn) j
    push Not at H
    exact ⟨k,hk,H⟩
  choose k hk a ha hp hb using bad
  let v := fun j i => (a j i : ℝ) / ((j+1:ℕ):ℝ)
  have hv (j i) : |v j i| ≤ 1 := by
    unfold v
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < ↑(j+1:ℕ)),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast ha j i
  have hv' (j) : ∃ i, |v j i| = 1 := by
    obtain ⟨i,hi⟩ := hp j
    refine ⟨i,?_⟩
    unfold v
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < ↑(j+1:ℕ)),div_eq_iff (by positivity),one_mul]
    exact_mod_cast hi
  obtain ⟨y,φ,hφ,hy,ht⟩ := extract v hv
  obtain ⟨t,hpos⟩ := h y hy (peak (v ∘ φ) y (fun j => hv' _) hy ht)
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hu : Tendsto (fun j => u (k (φ j))) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => (hx i).comp (hk'.comp hφ.tendsto_atTop)
  have hvy : Tendsto (v ∘ φ) atTop (𝓝 y) := tendsto_pi_nhds.mpr ht
  have hf := ((hc t).tendsto (x,y)).comp (hu.prodMk_nhds hvy)
  have hq : Tendsto (fun j => ((φ j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_succ (φ j)) hφ.tendsto_atTop)
  have hlt := (tendsto_const_nhds (x := C t) |>.div_atTop hq).eventually_lt hf hpos
  have ht' : ∀ᶠ j in atTop, ∀ i, t i ≤ φ j + 1 :=
    eventually_all.mpr fun i => (hφ.tendsto_atTop.eventually (eventually_ge_atTop (t i))).mono
      fun j hj => hj.trans (Nat.le_succ _)
  obtain ⟨j,hj,htj⟩ := (hlt.and ht').exists
  exact hj.not_ge (hb (φ j) t htj)

/-- Conversely one strict grid margin survives in the limit, as a weak
inequality at some sampling point. -/
lemma margin [Fintype ι] {q : ℕ} (x : α → ℝ) (u : ℕ → α → ℝ)
    (hx : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)))
    (F : (α → ℝ) → (ι → ℝ) → (Fin n → ℕ) → ℝ)
    (C : (Fin n → ℕ) → ℝ)
    (hc : ∀ t, Continuous (fun p : (α → ℝ) × (ι → ℝ) => F p.1 p.2 t))
    (hq : 0 < q)
    (hh : ∀ᶠ k in atTop,
      ∀ a : ι → ℤ, (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          C t / q < F (u k) (fun i => (a i : ℝ) / q) t)
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (hp : ∃ i, |y i| = 1) :
    ∃ (v : ι → ℝ) (t : Fin n → ℕ), (∀ i, |v i| ≤ 1) ∧
      (∀ i, |y i-v i| ≤ 1 / q) ∧ C t / q ≤ F x v t := by
  let a : ι → ℤ := fun i => ⌊y i * q⌋
  let v : ι → ℝ := fun i => (a i : ℝ) / q
  have ha (i) := snap q hq _ (hy i)
  obtain ⟨i,hi⟩ := hp
  by_contra h
  have hb (t : Fin n → Fin (q+1)) :
      F x v (fun i => t i) < C (fun i => t i) / q := by
    by_contra! hl
    exact h ⟨v,_,fun j => (ha j).2.2.1,fun j => (ha j).2.2.2,hl⟩
  have hu : Tendsto u atTop (𝓝 x) := tendsto_pi_nhds.mpr hx
  have E : ∀ᶠ k in atTop, ∀ t : Fin n → Fin (q+1),
      F (u k) v (fun j => t j) < C (fun j => t j) / q := by
    apply eventually_all.mpr
    intro t
    have H := ((hc (fun j => (t j).val)).tendsto (x,v)).comp
      (hu.prodMk_nhds (tendsto_const_nhds (x := v)))
    exact H.eventually_lt tendsto_const_nhds (hb t)
  obtain ⟨k,hk,ek⟩ := (hh.and E).exists
  obtain ⟨t,ht,he⟩ := hk a (fun j => (ha j).1) ⟨i,(ha i).2.1 hi⟩
  exact he.not_ge (ek (fun j => ⟨t j,Nat.lt_succ_of_le (ht j)⟩)).le

lemma dot_bound [Fintype β] (w y : β → ℝ) {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, |y i| ≤ c) :
    |∑ i, y i*w i| ≤ c*(∑ i, w i) := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right (hy i) (hw i)

lemma dot_sq [Fintype β] (w y : β → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, |y i| ≤ 1) :
    (∑ i, y i*w i)^2 ≤ (∑ i, w i)^2 := by
  have h := dot_bound w y hw hy
  rw [one_mul] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma dot_close [Fintype β] (w y z : β → ℝ) {q : ℕ} (_hq : 0 < q)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, |y i| ≤ 1) (hz : ∀ i, |z i| ≤ 1)
    (he : ∀ i, |y i-z i| ≤ 1 / q) :
    |(∑ i, y i*w i)^2 - (∑ i, z i*w i)^2| ≤ 2*(∑ i, w i)^2 / q := by
  have h := dot_bound w (fun i => y i - z i) hw he
  simp only [sub_mul,Finset.sum_sub_distrib] at h
  have a := dot_bound w y hw hy
  have b := dot_bound w z hw hz
  rw [sq_sub_sq,abs_mul]
  calc
    _ ≤ (1*(∑ i, w i) + 1*(∑ i, w i)) * (1 / (q:ℝ)*(∑ i, w i)) :=
      mul_le_mul ((abs_add_le _ _).trans (add_le_add a b)) h (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans a) ((abs_nonneg _).trans b))
    _ = _ := by ring

/-- In a genuine identity, the rounded residual is below the margin.
All weights are evaluations of monomials at nonnegative integral points. -/
lemma near_solution [Fintype α] [Fintype β]
    (u : α → ℝ) (w : β → ℝ)
    (x : Fin r × α → ℝ) (y z : Option (Fin m) × β → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hz : ∀ i, |z i| ≤ 1) {q : ℕ} (hq : 0 < q)
    (he : ∀ i, |y i-z i| ≤ 1 / q)
    (h : (∑ j, y (none,j)*w j)^2*(∑ i, (∑ j, x (i,j)*u j)^2) =
      ∑ i, (∑ j, y (some i,j)*w j)^2) :
    |(∑ j, z (none,j)*w j)^2*(∑ i, (∑ j, x (i,j)*u j)^2) -
      ∑ i, (∑ j, z (some i,j)*w j)^2| <
        (1+2*(∑ j, w j)^2*(r*(∑ j, u j)^2+m))/q := by
  let U := ∑ i, (∑ j, x (i,j)*u j)^2
  let Y := fun i : Option (Fin m) => (∑ j, y (i,j)*w j)^2
  let Z := fun i : Option (Fin m) => (∑ j, z (i,j)*w j)^2
  let B := 2*(∑ j, w j)^2/(q:ℝ)
  have hU : U ≤ r*(∑ j, u j)^2 := by
    have hc (i : Fin r) := dot_sq u (fun j => x (i,j)) hu (fun j => hx _)
    simpa [U] using sum_le_sum (s := univ) (fun i _ => hc i)
  have hU' : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hB (i) : |Y i-Z i| ≤ B := dot_close w (fun j => y (i,j)) (fun j => z (i,j))
    hq hw (fun _ => hy _) (fun _ => hz _) (fun _ => he _)
  have h₁ : |Z none * U - Y none * U| ≤ B * (r*(∑ j, u j)^2) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hU',abs_sub_comm]
    exact mul_le_mul (hB _) hU hU' ((abs_nonneg _).trans (hB none))
  have h₂ : |(∑ i, Y (some i))-(∑ i, Z (some i))| ≤ m*B := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := univ) (fun i _ => hB (some i))
  change Y none*U = ∑ i, Y (some i) at h
  rw [← h] at h₂
  refine lt_of_le_of_lt ((abs_sub_le _ (Y none*U) _).trans (add_le_add h₁ h₂)) ?_
  unfold B
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  field_simp
  linarith

lemma grid_cast [Fintype α] [Fintype β] (u : α → ℕ) (w : β → ℕ)
    (z : Fin r × α → ℤ) (a : Option (Fin m) × β → ℤ) (k q : ℕ) :
    (let U := fun j => (u j : ℚ)
    let W := fun j => (w j : ℚ)
    let X := fun i => (z i : ℚ) / ((k:ℚ)+1)
    let Y := fun i => (a i : ℚ) / q
    (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
      ∑ i, (∑ j, Y (some i,j)*W j)^2|) ↔
    (let U := fun j => (u j : ℝ)
    let W := fun j => (w j : ℝ)
    let X := fun i => (z i : ℝ) / ((k:ℝ)+1)
    let Y := fun i => (a i : ℝ) / q
    (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
      ∑ i, (∑ j, Y (some i,j)*W j)^2|) := by
  dsimp only
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

lemma separation_implies_grid [Fintype α] [Fintype β]
    (u : (Fin n → ℕ) → α → ℕ) (w : (Fin n → ℕ) → β → ℕ)
    (x : Fin r × α → ℝ) (z : ℕ → Fin r × α → ℤ)
    (ht : ∀ i, Tendsto (fun k => (z k i : ℝ) / ((k:ℝ)+1)) atTop (𝓝 (x i)))
    (h : ∀ y : Option (Fin m) × β → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*(w t j : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*(u t j : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*(w t j : ℝ))^2) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ k in atTop,
      ∀ a : Option (Fin m) × β → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j => ((u t) j : ℚ)
          let W := fun j => ((w t) j : ℚ)
          let X := fun i => (z k i : ℚ) / ((k:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2| := by
  let U := fun t j => (u t j : ℝ)
  let W := fun t j => (w t j : ℝ)
  let F := fun (x : Fin r × α → ℝ) (y : Option (Fin m) × β → ℝ) (t : Fin n → ℕ) =>
    |(∑ j, y (none,j)*W t j)^2*(∑ i, (∑ j, x (i,j)*U t j)^2) -
      ∑ i, (∑ j, y (some i,j)*W t j)^2|
  let C := fun t : Fin n → ℕ => (1+2*(∑ j, W t j)^2*(r*(∑ j, U t j)^2+m))
  have hc (t) : Continuous (fun p : (Fin r × α → ℝ) × (Option (Fin m) × β → ℝ) =>
      F p.1 p.2 t) := by
    unfold F
    fun_prop
  let b := fun (k : ℕ) i => (z k i : ℝ) / ((k:ℝ)+1)
  have hs : ∀ y : Option (Fin m) × β → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t, 0 < F x y t := by
    intro y hy hp
    obtain ⟨t,he⟩ := h y hy hp
    exact ⟨t,abs_pos.mpr (sub_ne_zero.mpr he)⟩
  obtain ⟨q,hq,hh⟩ := finite_separation x b ht F C hc hs
  refine ⟨q,hq,?_⟩
  filter_upwards [hh] with k hk
  intro a ha hp
  obtain ⟨t,h₁,h₂⟩ := hk a ha hp
  exact ⟨t,h₁,(grid_cast (u t) (w t) (z k) a _ _).mpr h₂⟩

lemma scaled_grid_implies_separation [Fintype α] [Fintype β]
    (u : (Fin n → ℕ) → α → ℕ) (w : (Fin n → ℕ) → β → ℕ)
    (x : Fin r × α → ℝ) (z : ℕ → Fin r × α → ℤ)
    (l φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hx : ∀ i, |x i| ≤ 1)
    (ht : ∀ i, Tendsto (fun k => (z (φ k) i : ℝ) / ((l (φ k):ℝ)+1)) atTop (𝓝 (x i)))
    (h : ∃ q : ℕ, 0 < q ∧ ∀ᶠ k in atTop,
      ∀ a : Option (Fin m) × β → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j => ((u t) j : ℚ)
          let W := fun j => ((w t) j : ℚ)
          let X := fun i => (z k i : ℚ) / ((l k:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2|) :
    ∀ y : Option (Fin m) × β → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*(w t j : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*(u t j : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*(w t j : ℝ))^2 := by
  let U := fun t j => (u t j : ℝ)
  let W := fun t j => (w t j : ℝ)
  let F := fun (x : Fin r × α → ℝ) (y : Option (Fin m) × β → ℝ) (t : Fin n → ℕ) =>
    |(∑ j, y (none,j)*W t j)^2*(∑ i, (∑ j, x (i,j)*U t j)^2) -
      ∑ i, (∑ j, y (some i,j)*W t j)^2|
  let C := fun t : Fin n → ℕ => (1+2*(∑ j, W t j)^2*(r*(∑ j, U t j)^2+m))
  have hc (t) : Continuous (fun p : (Fin r × α → ℝ) × (Option (Fin m) × β → ℝ) =>
      F p.1 p.2 t) := by
    unfold F
    fun_prop
  let b := fun (k : ℕ) i => (z k i : ℝ) / ((l k:ℝ)+1)
  obtain ⟨q,hq,hh⟩ := h
  have hh' : ∀ᶠ k in atTop,
      ∀ a : Option (Fin m) × β → ℤ, (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
      ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
        C t / q < F (b (φ k)) (fun i => (a i : ℝ) / q) t := by
    filter_upwards [hφ.tendsto_atTop.eventually hh] with k hk
    intro a ha hp
    obtain ⟨t,h₁,h₂⟩ := hk a ha hp
    exact ⟨t,h₁,(grid_cast (u t) (w t) (z (φ k)) a (l (φ k)) q).mp h₂⟩
  intro y hy hp
  obtain ⟨v,t,hv,he,hg⟩ := margin x (b ∘ φ) ht F C hc hq hh' y hy hp
  refine ⟨t,fun e => ?_⟩
  exact hg.not_gt (near_solution (U t) (W t) x y v
    (fun j => Nat.cast_nonneg _) (fun j => Nat.cast_nonneg _) hx hy hv hq he e)

/-- Uniform grid sizes for each support suffice. At depth L the candidate
array is allowed to change completely, with arbitrary precision b+1. -/
lemma grids_to_real (n m : ℕ)
    (h : ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (Q : ℕ → ℕ),
    (∀ l, 0 < Q l) ∧ ∀ L : ℕ, ∃ (b : ℕ) (z : Fin r × ↥T → ℤ),
    (∀ i, |z i| ≤ (b:ℤ)+1) ∧ ∀ l ≤ L,
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      let q := Q l
      ∀ a : Option (Fin m) × ↥S → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j : ↥T => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let W := fun j : ↥S => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let X := fun i => (z i : ℚ) / ((b:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2|) :
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (x : Fin r × ↥T → ℝ),
    (∀ i, |x i| ≤ 1) ∧ ∀ l : ℕ, let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
    ∀ y : Option (Fin m) × ↥S → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 := by
  obtain ⟨r,T,Q,hQ,H⟩ := h
  choose b z hz he using H
  let v := fun L i => (z L i : ℝ) / ((b L:ℝ)+1)
  have hv (L i) : |v L i| ≤ 1 := by
    unfold v
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (b L:ℝ)+1),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hz L i
  obtain ⟨x,φ,hφ,hx,ht⟩ := extract v hv
  refine ⟨r,T,x,hx,?_⟩
  intro l S
  refine scaled_grid_implies_separation (fun t : Fin n → ℕ => fun e : ↥T => e.val.prod (fun j k => (t j)^k))
    (fun t : Fin n → ℕ => fun e : ↥S => e.val.prod (fun j k => (t j)^k)) x z b φ hφ hx ht ⟨Q l,hQ l,?_⟩
  filter_upwards [eventually_ge_atTop l] with L hL
  exact he L l hL

/-- Conversely, one real example produces a single grid schedule, even
for rational approximations obtained by rounding its coefficients down. -/
lemma real_to_grids (n m : ℕ)
    (h : ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (x : Fin r × ↥T → ℝ),
    (∀ i, |x i| ≤ 1) ∧ ∀ l : ℕ, let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
    ∀ y : Option (Fin m) × ↥S → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) :
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (Q : ℕ → ℕ),
    (∀ l, 0 < Q l) ∧ ∀ L : ℕ, ∃ (b : ℕ) (z : Fin r × ↥T → ℤ),
    (∀ i, |z i| ≤ (b:ℤ)+1) ∧ ∀ l ≤ L,
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      let q := Q l
      ∀ a : Option (Fin m) × ↥S → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j : ↥T => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let W := fun j : ↥S => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let X := fun i => (z i : ℚ) / ((b:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2| := by
  obtain ⟨r,T,x,hx,he⟩ := h
  obtain ⟨z,hz,ht⟩ := snap_seq x hx
  have H (l : ℕ) := separation_implies_grid (fun t : Fin n → ℕ => fun e : ↥T => e.val.prod (fun j k => (t j)^k))
    (fun t : Fin n → ℕ => fun e : ↥(Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))) => e.val.prod (fun j k => (t j)^k)) x z ht (he l)
  choose Q hQ hq using H
  refine ⟨r,T,Q,hQ,fun L => ?_⟩
  have h := (eventually_all_finset (range (L+1))).mpr (fun l _ => hq l)
  obtain ⟨k,hk⟩ := h.exists
  exact ⟨k,z k,hz k,fun l hl => hk l (mem_range.mpr (Nat.lt_succ_of_le hl))⟩

open MvPolynomial
lemma assemble {S : Finset (Fin n →₀ ℕ)} (y : ↥S → ℝ) (t : Fin n → ℕ) :
    eval (fun j => (t j:ℝ)) (∑ e : ↥S, monomial e.val (y e)) =
      ∑ j : ↥S, y j*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ) := by
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_monomial]
  simp only [Finsupp.prod,Nat.cast_prod,Nat.cast_pow]

lemma resolve {S : Finset (Fin n →₀ ℕ)} (y : ↥S → ℝ) (j : ↥S) :
    coeff j.val (∑ e : ↥S, monomial e.val (y e)) = y j := by
  rw [coeff_sum,Finset.sum_eq_single j]
  · rw [coeff_monomial,if_pos rfl]
  · intro k _ h
    rw [coeff_monomial,if_neg (fun he => h (Subtype.ext he))]
  · simp

lemma natural_ext (p q : MvPolynomial (Fin n) ℝ)
    (h : ∀ t : Fin n → ℕ, eval (fun i => (t i:ℝ)) p = eval (fun i => (t i:ℝ)) q) :
    p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℝ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  have he : ∀ i, ∃ j : ℕ, (j:ℝ) = x i := fun i => hx i (Set.mem_univ _)
  choose t ht using he
  rw [← funext ht]
  exact h t

lemma restore (S : Finset (Fin n →₀ ℕ)) (f : MvPolynomial (Fin n) ℝ)
    (hs : f.support ⊆ S) (c : ℝ) :
    ∑ j : ↥S, monomial j.val (c*coeff j.val f) = C c * f := by
  simp only [← C_mul_monomial,← Finset.mul_sum]
  congr 1
  rw [← Finset.attach_eq_univ,Finset.sum_attach S (fun i => monomial i (coeff i f))]
  refine Eq.trans (Finset.sum_subset hs ?_).symm f.as_sum.symm
  intro i _ hi
  simp [MvPolynomial.notMem_support_iff.mp hi]

open MvPolynomial
lemma encode [Fintype ι] (p : ι → MvPolynomial (Fin n) ℝ) (hn : ∃ i, p i ≠ 0) :
    ∃ (l : ℕ) (c : ℝ), c ≠ 0 ∧
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      ∃ y : ι × ↥S → ℝ, (∀ i, |y i| ≤ 1) ∧ (∃ i, |y i| = 1) ∧
        ∀ i, ∑ j : ↥S, monomial j.val (y (i,j)) = C c * p i := by
  classical
  let l := univ.sup (fun i => (p i).totalDegree)
  let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
  have hs (i) : (p i).support ⊆ S := by
    intro e he
    refine mem_Iic.mpr (Finsupp.le_def.mpr fun j => ?_)
    change e j ≤ l
    exact (monomial_le_degreeOf j he).trans ((degreeOf_le_totalDegree _ _).trans
      (le_sup (f := fun i => (p i).totalDegree) (mem_univ i)))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hi
  let a := fun z : ι × ↥S => coeff z.2.val (p z.1)
  let v : ι × ↥S := (i,⟨e,hs i he⟩)
  have hv : 0 < |a v| := abs_pos.mpr (mem_support_iff.mp he)
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun z => |a z|) ⟨v,mem_univ _⟩
  have hj' : 0 < |a j| := hv.trans_le (hj _ (mem_univ v))
  let c := |a j|⁻¹
  refine ⟨l,c,(inv_pos.mpr hj').ne',fun z => c*a z,?_,⟨j,?_⟩,fun i => restore S _ (hs i) c⟩
  · intro z
    rw [abs_mul,abs_of_pos (show 0 < c from inv_pos.mpr hj')]
    exact (inv_mul_le_iff₀ hj').mpr (by rw [mul_one];exact hj _ (mem_univ _))
  · rw [abs_mul,abs_of_pos (show 0 < c from inv_pos.mpr hj'),inv_mul_cancel₀ hj'.ne']

open MvPolynomial
lemma obstruct (n m : ℕ)
    (h : ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (x : Fin r × ↥T → ℝ),
    (∀ i, |x i| ≤ 1) ∧ ∀ l : ℕ, let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
    ∀ y : Option (Fin m) × ↥S → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) :
    m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ) := by
  obtain ⟨r,T,x,_,hs⟩ := h
  intro hm
  let f := fun i : Fin r => ∑ e : ↥T, monomial e.val (x (i,e))
  have hf : IsSumSq (∑ i, f i^2) :=
    IsSumSq.sum (fun i _ => by rw [sq]; exact IsSumSq.mul_self _)
  obtain ⟨d,p,hd,he⟩ := PfisterJets.clear_sos _ (hm _ (PfisterJets.sos_push _ hf))
  let w : Option (Fin m) → MvPolynomial (Fin n) ℝ := fun i => Option.elim i d p
  obtain ⟨l,c,_,y,hy,hp,hw⟩ := encode w ⟨none,hd⟩
  obtain ⟨t,ht⟩ := hs l y hy hp
  let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
  let E := eval (fun i => (t i:ℝ))
  have hxy (i) : ∑ j : ↥S, y (i,j)*((j.val.prod (fun k e => t k ^ e) : ℕ) : ℝ) =
      E (C c * w i) := (assemble (fun j => y (i,j)) t).symm.trans (congrArg E (hw i))
  have hxx (i) : ∑ j : ↥T, x (i,j)*((j.val.prod (fun k e => t k ^ e) : ℕ) : ℝ) =
      E (f i) := (assemble (fun j => x (i,j)) t).symm
  have HH : (C c * d)^2*(∑ i, f i^2) = ∑ i, (C c * p i)^2 := by
    rw [mul_pow,mul_assoc,he,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_pow _ _ _).symm
  have e := congrArg E HH
  simp only [map_mul,map_pow,map_sum] at e
  dsimp only [S] at hxy
  apply ht
  simp only [hxy,hxx,map_mul]
  exact e

open MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

lemma shorten {K : Type*} [Field K] {a b : K} (hb : b ≠ 0)
    (p : Fin m → K) (h : b^2*a = ∑ i, p i^2) : IsSumSqOfLength m a := by
  refine ⟨fun i => p i/b,?_⟩
  simp only [← sq,div_pow,← Finset.sum_div,← h]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]

lemma polynomial_witness (h : m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin n) ℝ),
      (∃ i, p i ≠ 0) ∧
      ¬IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin n) ℝ) (∑ i, p i^2)) := by
  change ¬ ∀ a : MvRatFunc (Fin n) ℝ, IsSumSq a → IsSumSqOfLength m a at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨r,f,hf⟩ := isSumSq_exists_length ha
  obtain ⟨d,p,hd,he⟩ := GramSamples.clear_denom f
  let A := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have e : A d ^ 2*a = A (∑ i, p i^2) := by
    rw [hf,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change A d ^ 2 * (f i * f i) = A (p i^2)
    rw [map_pow,← sq,← mul_pow]
    exact congrArg (fun z => z^2) (he i)
  have h' : ¬IsSumSqOfLength m (A (∑ i, p i^2)) := by
    rintro ⟨v,hv⟩
    apply hn
    exact shorten ((map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hd) v
      (by simpa only [sq] using e.trans hv)
  refine ⟨r,p,?_,h'⟩
  by_contra! hz
  exact h' ⟨fun _ => 0,by simp [hz]⟩

open MvPolynomial
lemma avoid (p : Fin r → MvPolynomial (Fin n) ℝ)
    (h : ¬IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin n) ℝ) (∑ i, p i^2)))
    (c : ℝ) (hc : c ≠ 0)
    (g : Option (Fin m) → MvPolynomial (Fin n) ℝ)
    (hg : ∃ i, g i ≠ 0) :
    g none ^ 2 * (∑ i, (C c * p i)^2) ≠ ∑ i, g (some i)^2 := by
  intro he
  have hd : g none ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    have hh := GramSamples.anisotropic_mvPoly n (fun i => g (some i)) he.symm
    obtain ⟨i,hi⟩ := hg
    cases i with
    | none => exact hi hz
    | some i => exact hi (hh i)
  apply h
  let A := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hb : A (g none * C c) ≠ 0 :=
    (map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr
      (mul_ne_zero hd (MvPolynomial.C_ne_zero.mpr hc))
  apply shorten hb (fun i => A (g (some i)))
  have e : (g none*C c)^2*(∑ i, p i^2) = ∑ i, g (some i)^2 := by
    rw [mul_pow,mul_assoc,Finset.mul_sum]
    simpa only [mul_pow] using he
  simpa only [map_mul,map_pow,map_sum] using congrArg A e

open MvPolynomial
lemma recover_witness (n m : ℕ) (h : m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ)) :
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (x : Fin r × ↥T → ℝ),
    (∀ i, |x i| ≤ 1) ∧ ∀ l : ℕ, let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
    ∀ y : Option (Fin m) × ↥S → ℝ, (∀ i, |y i| ≤ 1) → (∃ i, |y i| = 1) →
      ∃ t : Fin n → ℕ, (∑ j, y (none,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 *
        (∑ i, (∑ j, x (i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2) ≠ ∑ i, (∑ j, y (some i,j)*((j.val.prod (fun i e => t i ^ e) : ℕ) : ℝ))^2 := by
  obtain ⟨r,p,hn,hp⟩ := polynomial_witness h
  obtain ⟨D,c,hc,x,hx,_,hf⟩ := encode p hn
  let T := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => D))
  refine ⟨r,T,x,hx,?_⟩
  intro l S y _ hy
  let g := fun i : Option (Fin m) => ∑ j : ↥S, monomial j.val (y (i,j))
  have hg : ∃ i, g i ≠ 0 := by
    obtain ⟨⟨i,j⟩,e⟩ := hy
    refine ⟨i,fun hz => ?_⟩
    have a : coeff j.val (g i) = y (i,j) := resolve _ j
    rw [hz,coeff_zero] at a
    rw [← a,abs_zero] at e
    exact zero_ne_one e
  by_contra! H
  apply avoid p hp c hc g hg
  apply natural_ext
  intro t
  let E := eval (fun i => (t i:ℝ))
  have hxy (i) : E (g i) = ∑ j : ↥S, y (i,j)*((j.val.prod (fun k e => t k ^ e) : ℕ) : ℝ) :=
    assemble (fun j => y (i,j)) t
  have hxx (i) : E (C c*p i) = ∑ j : ↥T, x (i,j)*((j.val.prod (fun k e => t k ^ e) : ℕ) : ℝ) :=
    (congrArg E (hf i)).symm.trans (assemble (fun j => x (i,j)) t)
  change E _ = E _
  rw [map_mul,map_pow]
  conv_rhs => rw [map_sum]
  conv_lhs => rhs;rw [map_sum]
  simp only [map_pow,hxy,hxx]
  exact H t

/-- The rational grid condition is exact, in every dimension and at every
length. No effective cap on the degree of possible denominators is used. -/
theorem grid_iff (n m : ℕ) :
    m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ) ↔
    ∃ (r : ℕ) (T : Finset (Fin n →₀ ℕ)) (Q : ℕ → ℕ),
    (∀ l, 0 < Q l) ∧ ∀ L : ℕ, ∃ (b : ℕ) (z : Fin r × ↥T → ℤ),
    (∀ i, |z i| ≤ (b:ℤ)+1) ∧ ∀ l ≤ L,
      let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => l))
      let q := Q l
      ∀ a : Option (Fin m) × ↥S → ℤ,
        (∀ i, |a i| ≤ (q:ℤ)) → (∃ i, |a i| = (q:ℤ)) →
        ∃ t : Fin n → ℕ, (∀ i, t i ≤ q) ∧
          let U := fun j : ↥T => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let W := fun j : ↥S => ((j.val.prod (fun i e => t i ^ e) : ℕ) : ℚ)
          let X := fun i => (z i : ℚ) / ((b:ℚ)+1)
          let Y := fun i => (a i : ℚ) / q
          (1+2*(∑ j, W j)^2*(r*(∑ j, U j)^2+m)) / q < |(∑ j, Y (none,j)*W j)^2*(∑ i, (∑ j, X (i,j)*U j)^2) -
            ∑ i, (∑ j, Y (some i,j)*W j)^2| :=
  ⟨fun h => real_to_grids n m (recover_witness n m h),
   fun h => obstruct n m (grids_to_real n m h)⟩
end
end PfisterGrid

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H4 := by
  intro h₁ h₂ n hn p hp
  by_contra! h
  have hs : 2^n-1 ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) :=
    fun x hx => (hp x hx).of_le (by omega)
  apply (PfisterGrid.grid_iff n (2^n-1)).mpr _ hs
  by_cases he : n = 3
  · exact h₁ n he
  · exact h₂ n (by omega)

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R3
