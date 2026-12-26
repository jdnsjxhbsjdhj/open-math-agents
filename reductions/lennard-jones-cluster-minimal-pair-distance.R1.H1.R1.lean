import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1
import Mathlib

-- Credit: @Gallium71
/-!
Kiessling and Wales, equation (12), for three through twelve atoms.
For a shape with shortest edge one, let A and B sum inverse sixth and
twelfth powers over its edges. Scaling all lengths by c gives B t² - A t
where t = c⁻⁶. Its minimum is -A²/(4B). Thus a counterexample must
maximize A²/B among shapes and satisfy A > 2B.

For N ≤ 5 we rule this out directly. At optimal scale the virial identity
allows replacing u²-u by 3u²-2u in the sum, with u the inverse sixth
power. Each edge costs at least -1/3 and a short edge costs at least 1.
For five atoms, five vertices of an octahedron give energy below -2.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H1_R1
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset

variable {N : ℕ}

lemma flat_energy (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    energy x =
    ∑ p ∈ ((univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2),
      (((dist (x p.1) (x p.2)) ^ 6)⁻¹ ^ 2 - ((dist (x p.1) (x p.2)) ^ 6)⁻¹) := by
  rw [energy, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show univ.filter (fun j : Fin N => i < j) = Ioi i by ext; simp]
  refine sum_congr rfl fun j _ => ?_
  simp only [pairEnergy, ← inv_pow, ← pow_mul, Nat.reduceMul]

lemma scaling (x : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hc : 0 < c) :
    let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
    let u := fun p : Fin N × Fin N => (dist (x p.1) (x p.2) ^ 6)⁻¹
    energy (fun i => c • x i) =
      ((c ^ 6)⁻¹)^2 * (∑ p ∈ S, (u p)^2) - (c ^ 6)⁻¹ * (∑ p ∈ S, u p) := by
  intro S u
  rw [flat_energy, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [u, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, mul_pow, mul_inv_rev]
  ring

lemma best_scale (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Function.Injective x)
    (hN : 3 ≤ N) :
    let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
    let u := fun p : Fin N × Fin N => (dist (x p.1) (x p.2) ^ 6)⁻¹
    let A := ∑ p ∈ S, u p
    let B := ∑ p ∈ S, (u p)^2
    0 < A ∧ 0 < B ∧ ∃ y : Fin N → EuclideanSpace ℝ (Fin 3),
      Function.Injective y ∧ energy y = -(A^2 / B) / 4 := by
  intro S u A B
  have ne : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_filter.mpr ⟨mem_univ _, by exact Nat.zero_lt_one⟩⟩
  have pos (p) (hp : p ∈ S) : 0 < u p := by
    have hd := dist_pos.mpr (hx.ne (mem_filter.mp hp).2.ne)
    unfold u
    positivity
  have ha : 0 < A := sum_pos pos ne
  have hb : 0 < B := sum_pos (fun p hp => pow_pos (pos p hp) 2) ne
  let c := (2 * B / A) ^ ((1 : ℝ) / 6)
  have hc : 0 < c := by unfold c; positivity
  have eq : c ^ 6 = 2 * B / A := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * B / A)]
    norm_num
  refine ⟨ha, hb, fun i => c • x i, (smul_right_injective _ hc.ne').comp hx, ?_⟩
  rw [scaling x c hc]
  change ((c ^ 6)⁻¹)^2 * B - (c ^ 6)⁻¹ * A = -(A^2 / B) / 4
  rw [eq]
  field_simp
  ring

lemma virial (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (hN : 3 ≤ N) :
    let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
    let u := fun p : Fin N × Fin N => (dist (x p.1) (x p.2) ^ 6)⁻¹
    (∑ p ∈ S, u p) = 2 * ∑ p ∈ S, (u p)^2 := by
  intro S u
  let A := ∑ p ∈ S, u p
  let B := ∑ p ∈ S, (u p)^2
  obtain ⟨_, hb, y, hy, ey⟩ := best_scale x hx.1 hN
  have h := hx.2 y hy
  rw [flat_energy, sum_sub_distrib, ey] at h
  change B - A ≤ -(A^2 / B) / 4 at h
  change 0 < B at hb
  field_simp at h
  change A = 2 * B
  nlinarith [sq_nonneg (A - 2*B)]

/-- A unit or shorter edge at optimal scale gives an energy lower bound. -/
lemma short_cost (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (hN : 3 ≤ N)
    (q : Fin N × Fin N) (hq : q.1 < q.2) (hd : dist (x q.1) (x q.2) ≤ 1) :
    let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
    (4 - (S.card : ℝ)) / 3 ≤ energy x := by
  intro S
  let u := fun p : Fin N × Fin N => (dist (x p.1) (x p.2) ^ 6)⁻¹
  have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ _, hq⟩
  have hu : 1 ≤ u q := by
    have hp := dist_pos.mpr (hx.1.ne hq.ne)
    exact (one_le_inv₀ (pow_pos hp 6)).mpr (pow_le_one₀ hp.le hd)
  have hs : (∑ p ∈ S, ((if q = p then (4 : ℝ) else 0) - 1)) ≤
      ∑ p ∈ S, (9 * (u p)^2 - 6 * u p) := by
    refine sum_le_sum fun p _ => ?_
    split_ifs with h
    · subst p
      nlinarith
    · nlinarith [sq_nonneg (3 * u p - 1)]
  rw [sum_sub_distrib, sum_ite_eq, if_pos hqS, sum_const, nsmul_eq_mul,
      sum_sub_distrib, ← mul_sum, ← mul_sum] at hs
  have hv : (∑ p ∈ S, u p) = 2 * ∑ p ∈ S, (u p)^2 := virial x hx hN
  rw [flat_energy, sum_sub_distrib]
  change _ ≤ (∑ p ∈ S, (u p)^2) - ∑ p ∈ S, u p
  linarith only [hv, hs]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trial_five :
    ∃ y : Fin 5 → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < -2 := by
  let a : ℝ := 4/5
  let y : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    ![(WithLp.toLp 2 ![a,0,0]), (WithLp.toLp 2 ![-a,0,0]), (WithLp.toLp 2 ![0,a,0]), (WithLp.toLp 2 ![0,-a,0]), (WithLp.toLp 2 ![0,0,a])]
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [y, a, funext_iff, Fin.forall_fin_succ] at h
  · have edges : ((univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2) =
        {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} := by decide
    rw [flat_energy, edges]
    have e (r : ℝ) : r^6 = (r^2)^3 := by ring
    simp only [e, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
    have h2 : y 2 = WithLp.toLp 2 ![0,a,0] := rfl
    have h3 : y 3 = WithLp.toLp 2 ![0,-a,0] := rfl
    have h4 : y 4 = WithLp.toLp 2 ![0,0,a] := rfl
    simp only [h2, h3, h4]
    norm_num [Fin.sum_univ_succ, y, a]

lemma few_atoms (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (hN : 3 ≤ N)
    (q : Fin N × Fin N) (hq : q.1 < q.2) (hd : dist (x q.1) (x q.2) ≤ 1) : 6 ≤ N := by
  by_contra! h
  by_cases hn : N = 5
  · subst N
    obtain ⟨y, hy, hy'⟩ := trial_five
    have hl := short_cost x hx hN q hq hd
    dsimp only at hl
    rw [show ((univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).card = 10 by decide] at hl
    norm_num at hl
    linarith only [hl, hx.2 y hy, hy']
  let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
  let u := fun p : Fin N × Fin N => (dist (x p.1) (x p.2) ^ 6)⁻¹
  have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ _, hq⟩
  have hu : 1 ≤ u q := by
    have hp := dist_pos.mpr (hx.1.ne hq.ne)
    exact (one_le_inv₀ (pow_pos hp 6)).mpr (pow_le_one₀ hp.le hd)
  have hs : (∑ p ∈ S, ((if q = p then (9 : ℝ) else 0) - 1)) ≤
      ∑ p ∈ S, (16 * (u p)^2 - 8 * u p) := by
    refine sum_le_sum fun p _ => ?_
    split_ifs with he
    · subst p
      nlinarith
    · nlinarith [sq_nonneg (4 * u p - 1)]
  rw [sum_sub_distrib, sum_ite_eq, if_pos hqS, sum_const, nsmul_eq_mul,
      sum_sub_distrib, ← mul_sum, ← mul_sum] at hs
  have hv : (∑ p ∈ S, u p) = 2 * ∑ p ∈ S, (u p)^2 := virial x hx hN
  have hc : S.card ≤ 6 := by
    unfold S
    rcases (show N = 3 ∨ N = 4 by omega) with h3 | h4
    · subst N; decide
    · subst N; decide
  have hc' : (S.card : ℝ) ≤ 6 := by exact_mod_cast hc
  linarith only [hv, hs, hc']

/-- A strict improvement in the shape quotient for orders 6 through 7. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 7 →
    let S := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let A := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, (dist (z p.1) (z p.2) ^ 6)⁻¹
    let B := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, ((dist (z p.1) (z p.2) ^ 6)⁻¹)^2
    ∀ z : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective z →
      (∀ p ∈ S, 1 ≤ dist (z p.1) (z p.2)) →
      (∃ p ∈ S, dist (z p.1) (z p.2) = 1) →
      2 * B z < A z →
      ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧
        (A z)^2 / B z < (A y)^2 / B y

/-- A strict improvement in the shape quotient for orders 8 through 12. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 12 →
    let S := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let A := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, (dist (z p.1) (z p.2) ^ 6)⁻¹
    let B := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, ((dist (z p.1) (z p.2) ^ 6)⁻¹)^2
    ∀ z : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective z →
      (∀ p ∈ S, 1 ≤ dist (z p.1) (z p.2)) →
      (∃ p ∈ S, dist (z p.1) (z p.2) = 1) →
      2 * B z < A z →
      ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧
        (A z)^2 / B z < (A y)^2 / B y

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R1.H1 := by
  intro h1 h2 n hn hn' x hx i j hij
  by_contra! bad
  let S := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  let A := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
    ∑ p ∈ S, (dist (z p.1) (z p.2) ^ 6)⁻¹
  let B := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
    ∑ p ∈ S, ((dist (z p.1) (z p.2) ^ 6)⁻¹)^2
  have ex : ∃ p ∈ S, dist (x p.1) (x p.2) < 1 := by
    rcases hij.lt_or_gt with h | h
    · exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _, h⟩, bad⟩
    · exact ⟨(j,i), mem_filter.mpr ⟨mem_univ _, h⟩, (dist_comm _ _).trans_lt bad⟩
  obtain ⟨p, hp, hp'⟩ := ex
  obtain ⟨q, hq, hmin⟩ := S.exists_min_image (fun k => dist (x k.1) (x k.2)) ⟨p, hp⟩
  let d := dist (x q.1) (x q.2)
  have hq' : q.1 < q.2 := (mem_filter.mp hq).2
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hq'.ne)
  have hd' : d < 1 := lt_of_le_of_lt (hmin p hp) hp'
  have hn6 := few_atoms x hx hn q hq' hd'.le
  let z := fun k => d⁻¹ • x k
  have hz : Function.Injective z := (smul_right_injective _ (inv_pos.mpr hd).ne').comp hx.1
  have dz (k l) : dist (z k) (z l) = dist (x k) (x l) / d := by
    simp only [z, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  have lo (k) (hk : k ∈ S) : 1 ≤ dist (z k.1) (z k.2) := by
    rw [dz, le_div_iff₀ hd, one_mul]
    exact hmin k hk
  have hit : ∃ k ∈ S, dist (z k.1) (z k.2) = 1 :=
    ⟨q, hq, (dz _ _).trans (div_self hd.ne')⟩
  have mult (k l) : (dist (z k) (z l) ^ 6)⁻¹ = d^6 * (dist (x k) (x l) ^ 6)⁻¹ := by
    rw [dz, div_pow, inv_div, div_eq_mul_inv]
  have az : A z = d^6 * A x := by
    unfold A
    rw [mul_sum]
    exact sum_congr rfl fun k _ => mult _ _
  have bz : B z = (d^6)^2 * B x := by
    unfold B
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [mult, mul_pow]
  have hv : A x = 2 * B x := virial x hx hn
  have hb : 0 < B x := (best_scale x hx.1 hn).2.1
  have hcrit : 2 * B z < A z := by
    rw [az, bz, hv]
    have hlt : d^6 < 1 := pow_lt_one₀ hd.le hd' (by decide)
    nlinarith only [mul_pos (mul_pos (pow_pos hd 6) hb) (sub_pos.mpr hlt)]
  have improve : ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧
      (A z)^2 / B z < (A y)^2 / B y := by
    rcases le_or_gt n 7 with h | h
    · exact h1 n hn6 h z hz lo hit hcrit
    · exact h2 n (by omega) hn' z hz lo hit hcrit
  obtain ⟨y, hy, hbetter⟩ := improve
  obtain ⟨_, _, w, hw, ew⟩ := best_scale y hy hn
  change energy w = -((A y)^2 / B y) / 4 at ew
  have he : energy x = B x - A x := by rw [flat_energy, sum_sub_distrib]
  have eq : (A z)^2 / B z = 4 * B x := by
    rw [az, bz, hv]
    field_simp
    ring
  linarith only [hbetter, eq, he, hv, ew, hx.2 w hw]

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H1_R1
