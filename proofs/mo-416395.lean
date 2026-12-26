import OMAStatements.S_mo_416395
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## From a smooth compact Dirichlet manifold to the local data

Use a finite smooth coordinate cover with subordinate real smooth cutoffs
χ_i supported compactly in the charts and normalized by ∑ χ_i² = 1
(divide any partition by its pointwise Euclidean length). Arrange that
each chart lies in the cube (0,π)ⁿ or its closure at the flat face in a
boundary chart, by shrinking the patches and a coordinate dilation.
Write ρ_i dx for the volume density. In the real Hilbert space L²(M,dV)
use an orthonormal real Dirichlet eigenbasis v_j, eigenvalues L_j>0.
This basis is given in the question. A real basis also computes the
complex multiplicities, by complexification. Green's identity gives
∫ |grad v_j|² dV = L_j. The lowest positive eigenvalue is L_0.

On each cube set F_ij = √(2ρ_i) χ_i v_j, using zero extension outside
the patch. The trace is zero on the flat face by the Dirichlet condition.
At the other edges of the patch the cutoff already vanishes. For k in
ℕⁿ put s_k = (2/π)^(n/2) ∏ sin((k_l+1)x_l). Set a_ik on the manifold
equal to √(2/ρ_i) χ_i s_k on the patch and zero elsewhere. Its squared
norm is ≤ 2, since χ_i² ≤ 1 and s_k is normalized. Thus B=2r works
for r charts. Its inner product with v_j equals the cube coefficient
of F_ij. Ordinary sine Parseval (odd extension in each coordinate) and
the cutoff identity make the summed mass exactly 2.

For each l, replace the l-th sine by the cosine at the same frequency.
These products are still orthonormal. Integration by parts identifies
the corresponding coefficient of ∂_l F_ij with (k_l+1) times the sine
coefficient. There is no boundary term. Finite Bessel and summation over
l and i bound the weighted sum on any finite frequency set by the sum of
the cube gradient energies. By the product rule, |a+b|² ≤ 2|a|²+2|b|²,
bounded first derivatives of the fixed factors, and uniform comparability
of the volume and metric on each compact cutoff support, this is at most
K(1 + L_j). Take C = K(1 + 1/L_0) with K positive. This verifies every
local hypothesis, without Sobolev embedding or any eigenvalue count.

## Series argument, checked below

Half the normalized mass suffices. A frequency with E above 2 C L_j
is charged to the energy. Otherwise the product of the squared coordinate
frequencies is at most (2 C L_j)^n. Its reciprocal defines a summable
weight by the one-dimensional p-series and induction on dimension.
Sum first over an arbitrary finite set of eigenfunctions. Bessel on the
manifold bounds the total paid at each frequency independently of that set.
This gives convergence for all real p ≥ n. No sharp threshold is claimed.
-/
namespace Eigen416395
open OMA.S_mo_416395 Finset

noncomputable def w {n : ℕ} (k : Modes n) : ℝ := ∏ i, 1 / ((k i : ℝ) + 1)^2

lemma pos {n : ℕ} (k : Modes n) : 0 < w k :=
  Finset.prod_pos fun i _ => by positivity

lemma sum_w (n : ℕ) : Summable (@w n) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have u : Summable (fun j : ℕ => 1 / ((j : ℝ)+1)^2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).summable_iff.mp
    refine (u.mul_of_nonneg ih (fun i => by dsimp; positivity) (fun k => (pos k).le)).congr ?_
    rintro ⟨x,k⟩
    simp [w, Fin.prod_univ_succ, Fin.consEquiv, mul_comm]

variable {n : ℕ}

lemma charge (k : Modes n) {t : ℝ} (ht : 0 < t) :
    1 ≤ E k / t + t ^ n * w k := by
  have wk := pos k
  by_cases h : t ≤ E k
  · have he : 1 ≤ E k / t := (one_le_div ht).mpr h
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have hb : (∏ i, ((k i : ℝ)+1)^2) ≤ t^n := by
    have g : (∏ i, ((k i : ℝ)+1)^2) ≤ ∏ _i : Fin n, t := by
      refine prod_le_prod (fun i _ => by positivity) (fun i hi => ?_)
      exact le_trans (single_le_sum (f := fun l => ((k l : ℝ)+1)^2)
        (fun _ _ => sq_nonneg _) hi) (le_of_not_ge h)
    simpa using g
  have hw : 1 ≤ t ^ n * w k := by
    unfold w
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← mul_div_assoc, mul_one]
    exact (one_le_div (Finset.prod_pos fun i _ => by positivity)).mpr hb
  exact hw.trans (le_add_of_nonneg_left (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) ht.le))

lemma row {c : Modes n → ℝ} (hc : ∀ k, 0 ≤ c k) (s : Finset (Modes n))
    (hs : 1 ≤ ∑ k ∈ s, c k) {C l : ℝ} (hC : 0 < C) (hl : 0 < l)
    (he : (∑ k ∈ s, E k * c k) ≤ C * l) :
    1 / l^n ≤ (2 * (2*C)^n) * ∑ k ∈ s, w k * c k := by
  have t : 0 < 2*C*l := by positivity
  have g : (∑ k ∈ s, c k) ≤ (∑ k ∈ s, E k * c k) / (2*C*l) +
      (2*C*l)^n * ∑ k ∈ s, w k * c k := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    simpa only [add_mul, div_mul_eq_mul_div, mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right (charge k t) (hc k)
  have z : (∑ k ∈ s, E k * c k) / (2*C*l) ≤ 1/2 := by
    rw [div_le_iff₀ t]; linarith
  rw [div_le_iff₀ (by positivity : 0 < l^n)]
  rw [mul_pow] at g
  nlinarith only [hs, g, z]

lemma total {c : ℕ → Modes n → ℝ} (s : ℕ → Finset (Modes n))
    (hc : ∀ j k, 0 ≤ c j k) {B : ℝ} (hB : 0 < B)
    (hb : ∀ (J : Finset ℕ) k, ∑ j ∈ J, c j k ≤ B) (J : Finset ℕ) :
    (∑ j ∈ J, ∑ k ∈ s j, w k * c j k) ≤ (∑' k : Modes n, w k) * B := by
  classical
  let T := J.biUnion s
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ T, w k * c j k := by
      refine sum_le_sum fun j hj => sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact fun k hk => mem_biUnion.mpr ⟨j,hj,hk⟩
      · exact fun k _ _ => mul_nonneg (pos k).le (hc j k)
    _ = ∑ k ∈ T, w k * ∑ j ∈ J, c j k := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ k ∈ T, w k * B := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb J k) (pos k).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_w n).sum_le_tsum T (fun k _ => (pos k).le)) hB.le

end Eigen416395

open OMA.S_mo_416395 Eigen416395 Finset Filter
theorem OMA.solution : type_of% @OMA.S_mo_416395.main := by
  intro n _ H _ _ v L hv hL hmin r a B C hB hC hb hm he p hp
  have hc : ∀ j k, 0 ≤ mass a v j k := fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ (J : Finset ℕ) k, (∑ j ∈ J, mass a v j k) ≤ B := by
    intro J k
    unfold mass
    rw [sum_comm]
    exact le_trans (sum_le_sum (fun i _ => hv.sum_inner_products_le (a i k))) (hb k)
  have enough (j : ℕ) : ∃ s : Finset (Modes n), 1 ≤ ∑ k ∈ s, mass a v j k := by
    exact ((hm j).eventually (le_mem_nhds (show (1 : ℝ) < 2 by norm_num))).exists
  choose s hs using enough
  have hnat : Summable fun j => 1 / (L j)^n := by
    refine summable_of_sum_le (c := (2 * (2*C)^n) * ((∑' k : Modes n, w k) * B))
      (fun j => by have := hL j; dsimp; positivity) ?_
    intro J
    have u := total s hc hB hcol J
    refine (sum_le_sum (s := J) (fun j _ => row (hc j) (s j) (hs j) hC (hL j) (he j (s j)))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  refine Summable.of_nonneg_of_le (fun j => by have := hL j; positivity) ?_
    (hnat.mul_right (1 / L 0 ^ (p - (n : ℝ))))
  intro j
  have h0 := hL 0
  have hj := hL j
  rw [one_div_mul_one_div, ← Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ L j ^ (n : ℝ) * L j ^ (p - (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le (hmin j) (sub_nonneg.mpr hp)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hj]; ring_nf
