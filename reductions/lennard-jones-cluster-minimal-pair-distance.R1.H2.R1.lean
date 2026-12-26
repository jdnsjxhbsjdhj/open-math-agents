import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1
import Mathlib

-- Credit: @Gallium71
/-!
# A size-independent separation estimate and two remaining problems

For an optimal cluster, deleting any atom and placing it outside a supporting
plane at one optimal bond length from an exposed atom gives a site energy
at most -1/4. Write d for the closest distance. Packing d/2-balls around
atoms ordered by increasing distance r from a site bounds rank k by
(2r+d)^3/d^3. If d ≤ 29/40, two polynomial tangent inequalities give
-V(r) ≤ 225/(2r+d)^6. Summing the smaller of 1/4 and 225/(k² d^6)
over the atoms other than the selected pair contradicts the site bound.
This proves d > 29/40 unconditionally, without a limit on N.

The same summation controls all atoms outside radius R ≥ 8 by
48/R³ + 1/R⁶. Thus the radius-eight part of every site energy is below
-3/20. In H1, an independent bounded packing estimate of 26 for all
but the selected neighbour would rule out d ≤ 3/4.

For 3/4 < d < 1, H2 asks for a better shape among distinct tuples.
If A and B are sums of inverse sixth and twelfth powers, scaling
by c gives energy B t² - A t with t = c⁻⁶. Every optimizer has A = 2B,
and a trial shape y realizes energy -A(y)²/(4B(y)) after dilation.

Source for the potential and question: Kiessling and Wales,
https://arxiv.org/abs/2511.15008, equations (1), (2), (12).
The unconditional bound here is weaker than the numerical constants
in the literature. The two hypotheses remain to be proved.
-/
namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1

open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset MeasureTheory Metric
variable {N : ℕ}


/-- Count disjoint balls of radius d/2 about the points in the selected ball. -/
lemma packing (x : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) {d R : ℝ} (hd : 0 < d) (hr : 0 ≤ R)
    (sep : ∀ i j, i ≠ j → d ≤ dist (x i) (x j))
    (inside : ∀ i ∈ S, dist c (x i) ≤ R) :
    (S.card : ℝ) * d^3 ≤ (2 * R + d)^3 := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have vpos : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have vol (y : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (h : 0 < r) :
      volume.real (ball y r) = r^3 * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume y h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [V, measureReal_def]
  let f := fun i => ball (x i) (d/2)
  have dis : (↑S : Set (Fin N)).PairwiseDisjoint f := by
    intro i _ j _ h
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have hi := mem_ball.mp hy
    have hj := mem_ball.mp hy'
    linarith only [hi, hj, dist_triangle_left (x i) (x j) y, sep i j h]
  have sub : (⋃ i ∈ S, f i) ⊆ ball c (R + d/2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_ball, dist_comm]
    exact lt_of_le_of_lt (dist_triangle _ (x i) _)
      (add_lt_add_of_le_of_lt (inside i hi) ((dist_comm _ _).trans_lt (mem_ball.mp hyi)))
  have h := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), vol c _ (by positivity)] at h
  have hf (i) : volume.real (f i) = (d/2)^3 * V := vol (x i) _ (by positivity)
  simp only [hf, sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ vpos
  linarith only [h]

lemma sixth_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    6*x*y^5 ≤ x^6 + 5*y^6 := by
  rw [← sub_nonneg, show x^6 + 5*y^6 - 6*x*y^5 =
    (x-y)^2 * (x^4 + 2*x^3*y + 3*x^2*y^2 + 4*x*y^3 + 5*y^4) by ring]
  positivity

lemma seventh_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^6*(7*y - 6*x) ≤ y^7 := by
  rw [← sub_nonneg, show y^7 - x^6*(7*y - 6*x) =
    (x-y)^2 * (y^5 + 2*x*y^4 + 3*x^2*y^3 + 4*x^3*y^2 + 5*x^4*y + 6*x^5) by ring]
  positivity

/-- A tangent at 3/4 in reciprocal distance controls the entire attractive tail. -/
lemma tail_weight {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (h : d ≤ 29/40) :
    -pairEnergy r * ((2*r+d)^3)^2 ≤ 225 := by
  by_cases hn : -pairEnergy r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)).trans (by norm_num)
  have hw := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2*r+d) (by linarith : 2*r+d ≤ 2*r+29/40) 6)
    (le_of_not_ge hn)
  rw [← pow_mul]
  apply le_trans hw
  let a : ℝ := 3/4
  let k := a^5 / (29/40)
  let b := (1 + 5*a^6 + 12*k) / (7*k)
  have hk : 0 < k := by norm_num [k,a]
  have hb : 0 < b := by unfold b; positivity
  have h1 : r^6 - 1 ≤ k * r^5 * (7*(b*r) - 6*(2*r+29/40)) := by
    have ht := sixth_tangent 1 (3/4*r) (by norm_num) (by positivity)
    norm_num [b,k,a]
    linarith only [ht]
  have h2 := seventh_tangent (2*r+29/40) (b*r) (by positivity) (by positivity)
  have h3 : k*b^7 ≤ 225 := by norm_num [b,k,a]
  have ht : (r^6 - 1) * (2*r+29/40)^6 ≤ 225*r^12 := by
    calc
      _ ≤ k * r^5 * (7*(b*r) - 6*(2*r+29/40)) * (2*r+29/40)^6 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k * r^5 * ((2*r+29/40)^6 * (7*(b*r) - 6*(2*r+29/40))) := by ring
      _ ≤ k * r^5 * (b*r)^7 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = k * b^7 * r^12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  unfold pairEnergy
  field_simp
  linarith only [ht]

/-- The kth largest radius contribution is bounded by both m² and C²/k².
Sum the first part directly and telescope the second part. -/
lemma sum_envelope {ι : Type} [DecidableEq ι] (r w : ι → ℝ) (S : Finset ι)
    {m C : ℝ} (hm : 0 < m) (hc : 0 < C)
    (cap : ∀ i ∈ S, w i ≤ m^2)
    (rank : ∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, r j ≤ r i) →
      w i * (T.card : ℝ)^2 ≤ C^2) :
    (∑ i ∈ S, w i) ≤ 2*C*m + m^2 := by
  have cheap (T : Finset ι) (ht : T ⊆ S) : (∑ i ∈ T, w i) ≤ (T.card : ℝ)*m^2 := by
    simpa only [nsmul_eq_mul] using T.sum_le_card_nsmul w (m^2) (fun i h => cap i (ht h))
  have aux (T : Finset ι) (ht : T ⊆ S) (big : C ≤ T.card*m) :
      (∑ i ∈ T, w i) ≤ 2*C*m + m^2 - C^2 / T.card := by
    induction T using Finset.induction_on_max_value r with
    | empty => simp at big; linarith
    | insert a T ha hmax ih =>
      have ht' : T ⊆ S := (subset_insert _ _).trans ht
      have bound := rank _ ht a (mem_insert_self _ _) (by
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · exact le_rfl
        · exact hmax j h)
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at big bound ⊢
      let n : ℝ := T.card
      have hn : 0 ≤ n := Nat.cast_nonneg _
      have hp : 0 < n+1 := by positivity
      by_cases h : C ≤ n*m
      · have hn' : 0 < n := pos_of_mul_pos_left (hc.trans_le h) hm.le
        have b1 : w a ≤ C^2 / (n+1)^2 := (le_div_iff₀ (by positivity)).mpr bound
        have b2 : C^2 / (n+1)^2 ≤ C^2 / n - C^2 / (n+1) := by
          field_simp
          nlinarith only [sq_nonneg C]
        rw [sum_insert ha]
        change w a + _ ≤ 2*C*m + m^2 - C^2 / (n+1)
        have prev : (∑ i ∈ T, w i) ≤ 2*C*m + m^2 - C^2 / n := ih ht' h
        linarith only [prev, b1, b2]
      · have b1 := cheap _ ht
        rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at b1
        have b2 : C^2 / (n+1) ≤ C*m := by
          rw [div_le_iff₀ hp]
          change C ≤ (n+1)*m at big
          nlinarith only [mul_le_mul_of_nonneg_left big hc.le]
        change (∑ i ∈ insert a T, w i) ≤ (n+1)*m^2 at b1
        change _ ≤ 2*C*m + m^2 - C^2 / (n+1)
        linarith only [b1, b2, mul_le_mul_of_nonneg_right (not_le.mp h).le hm.le]
  rcases le_total C ((S.card : ℝ)*m) with h | h
  · exact (aux S Subset.rfl h).trans (sub_le_self _ (by positivity))
  · linarith only [cheap S Subset.rfl, mul_le_mul_of_nonneg_right h hm.le,
      mul_pos hc hm, sq_nonneg m]

lemma cap_quarter (r : ℝ) : -pairEnergy r ≤ (1/2 : ℝ)^2 := by
  have e : (r^12)⁻¹ = ((r^6)⁻¹)^2 := by rw [inv_pow, ← pow_mul]
  unfold pairEnergy
  rw [e]
  nlinarith only [sq_nonneg ((r^6)⁻¹ - 1/2)]

lemma attraction (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (S : Finset (Fin N)) {d : ℝ} (hd : 0 < d) (h : d ≤ 29/40)
    (sep : ∀ a b, a ≠ b → d ≤ dist (x a) (x b)) (hi : i ∉ S) :
    (∑ j ∈ S, -pairEnergy (dist (x i) (x j))) ≤ 15/d^3 + 1/4 := by
  let C := 15/d^3
  have hc : 0 < C := by unfold C; positivity
  rw [show 15/d^3 + 1/4 = 2*C*(1/2) + (1/2)^2 by unfold C; ring]
  refine sum_envelope (fun j => dist (x i) (x j)) _ S (by norm_num) hc
    (fun j _ => cap_quarter _) ?_
  intro T ht j hj hmax
  have hr := hd.trans_le (sep i j (by rintro rfl; exact hi (ht hj)))
  have hp := packing x (x i) T hd hr.le sep hmax
  have hw := tail_weight hr hd h
  by_cases hn : -pairEnergy (dist (x i) (x j)) ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)).trans (sq_nonneg C)
  have ht' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (le_of_not_ge hn)).trans hw
  unfold C
  rw [div_pow, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  simpa only [show (15:ℝ)^2 = 225 by norm_num] using ht'

/-- Convert the unordered energy to an ordered sum. The diagonal is zero
under Lean's inverse convention and never used as a physical bond. -/
lemma doubled (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    2 * energy x = ∑ a, ∑ b, pairEnergy (dist (x a) (x b)) := by
  let F := fun a b => if a < b then pairEnergy (dist (x a) (x b)) else (0:ℝ)
  have eq : energy x = ∑ a, ∑ b, F a b := by
    unfold energy F
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, show univ.filter (fun j : Fin N => i < j) = Ioi i by ext; simp]
  rw [eq, two_mul]
  conv_lhs => lhs; rw [sum_comm (f := F)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [F,h,not_lt.mpr h.le]
  · subst b; simp [F, pairEnergy]
  · simp [F,h,not_lt.mpr h.le,dist_comm (x b) (x a)]

lemma split_site (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    let S := univ.erase i
    2 * energy x = (∑ a ∈ S, ∑ b ∈ S, pairEnergy (dist (x a) (x b))) +
      2 * ∑ j ∈ S, pairEnergy (dist (x i) (x j)) := by
  intro S
  rw [doubled, ← sum_erase_add _ _ (mem_univ i)]
  have eq (a : Fin N) : (∑ b, pairEnergy (dist (x a) (x b))) =
      (∑ b ∈ S, pairEnergy (dist (x a) (x b))) + pairEnergy (dist (x i) (x a)) := by
    rw [dist_comm (x i) (x a)]
    exact (sum_erase_add _ _ (mem_univ i)).symm
  simp_rw [eq]
  rw [sum_add_distrib, dist_self, show pairEnergy 0 = 0 by simp [pairEnergy]]
  unfold S
  ring

lemma best_site (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i : Fin N) (p : EuclideanSpace ℝ (Fin 3)) (hp : ∀ j, j ≠ i → p ≠ x j) :
    (∑ j ∈ univ.erase i, pairEnergy (dist (x i) (x j))) ≤
      ∑ j ∈ univ.erase i, pairEnergy (dist p (x j)) := by
  let y := Function.update x i p
  have hy : y i = p := Function.update_self _ _ _
  have hy' (a) (h : a ≠ i) : y a = x a := Function.update_of_ne h _ _
  have hinj : Function.Injective y := by
    intro a b hab
    by_cases h : a = i
    · subst a
      by_contra hn
      exact hp b (Ne.symm hn) (by rwa [hy, hy' b (Ne.symm hn)] at hab)
    by_cases h' : b = i
    · subst b
      exact (hp a h (by rw [hy' a h, hy] at hab; exact hab.symm)).elim
    apply hx.1
    rwa [hy' a h, hy' b h'] at hab
  have h := mul_le_mul_of_nonneg_left (hx.2 y hinj) (by norm_num : (0:ℝ) ≤ 2)
  rw [split_site x i, split_site y i] at h
  have eq : (∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, pairEnergy (dist (y a) (y b))) =
      ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, pairEnergy (dist (x a) (x b)) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [hy' a (mem_erase.mp ha).1, hy' b (mem_erase.mp hb).1]
  have eq' : (∑ j ∈ univ.erase i, pairEnergy (dist (y i) (y j))) =
      ∑ j ∈ univ.erase i, pairEnergy (dist p (x j)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hy, hy' j (mem_erase.mp hj).1]
  rw [eq, eq'] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (by norm_num)

/-- The environment of any atom contributes at most -1/4: remove it,
then place it one optimal bond beyond a supporting plane. -/
lemma site_upper (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) :
    (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) ≤ -1/4 := by
  let S := univ.erase i
  have hj : j ∈ S := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image (fun k => x k 0) ⟨j,hj⟩
  let r := (2:ℝ)^((1:ℝ)/6)
  have hr : 0 < r := by unfold r; positivity
  have he : r^6 = 2 := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  let p := x b + EuclideanSpace.single (0 : Fin 3) r
  have lower (k) (hk : k ∈ S) : r ≤ dist p (x k) := by
    have h : r ≤ (p - x k) 0 := by
      simp [p]
      linarith only [hmax k hk]
    rw [dist_eq_norm]
    exact h.trans ((le_abs_self _).trans (PiLp.norm_apply_le (p-x k) 0))
  have hp : ∀ k, k ≠ i → p ≠ x k := by
    intro k h
    exact dist_pos.mp (hr.trans_le (lower k (mem_erase.mpr ⟨h,mem_univ _⟩)))
  refine (best_site x hx i p hp).trans ?_
  let g := fun k => pairEnergy (dist p (x k))
  have eg : g b = -1/4 := by
    have h : dist p (x b) = r := by
      simp [p, dist_eq_norm, abs_of_pos hr]
    unfold g pairEnergy
    rw [h, show r^12 = 4 by rw [show 12 = 6 * 2 by decide, pow_mul, he]; norm_num, he]
    norm_num
  have neg (k) (hk : k ∈ S) : g k ≤ 0 := by
    have h6 := he.ge.trans (pow_le_pow_left₀ hr.le (lower k hk) 6)
    have ht : 1 ≤ dist p (x k)^6 := by linarith only [h6]
    unfold g pairEnergy
    apply sub_nonpos.mpr
    apply inv_anti₀ (by linarith only [ht])
    rw [show 12 = 6 * 2 by decide, pow_mul]
    exact le_self_pow₀ ht (by decide)
  change S.sum g ≤ _
  rw [← sum_erase_add S g hb]
  exact (add_le_of_nonpos_left (sum_nonpos fun k hk => neg k (mem_erase.mp hk).2)).trans eg.le

lemma edge_barrier {d : ℝ} (hd : 0 < d) (h : d ≤ 29/40) :
    15/d^3 < pairEnergy d := by
  have ht := pow_le_pow_left₀ hd.le h 9
  have hu := pow_le_pow_left₀ hd.le h 6
  unfold pairEnergy
  field_simp
  linarith only [ht,hu]

lemma separation (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    29/40 < dist (x i) (x j) := by
  by_contra! h
  have hd := dist_pos.mpr (hx.1.ne hij)
  have hsite := site_upper x hx i j hij
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [← sum_erase_add _ _ hj] at hsite
  have ht := attraction x i ((univ.erase i).erase j) hd h near (by simp)
  rw [sum_neg_distrib] at ht
  linarith only [hsite, ht, edge_barrier hd h]

lemma all_pairs (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) : 29/40 < dist (x i) (x j) := by
  let S := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hm : (i,j) ∈ S := by simp [S,hij]
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun a => dist (x a.1) (x a.2)) ⟨_,hm⟩
  apply lt_of_lt_of_le _ (hmin _ hm)
  exact separation x hx p.1 p.2 (mem_filter.mp hp).2
    (fun a b hab => hmin (a,b) (by simp [S,hab]))

/-- The total attractive contribution past any radius R ≥ 8 is at most
48/R³ + 1/R⁶. The selected outer set may have arbitrarily many points. -/
lemma far_field (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (S : Finset (Fin N)) {R : ℝ} (hr : 8 ≤ R)
    (sep : ∀ a b, a ≠ b → 29/40 ≤ dist (x a) (x b))
    (far : ∀ j ∈ S, R ≤ dist (x i) (x j)) :
    (∑ j ∈ S, -pairEnergy (dist (x i) (x j))) ≤ 48/R^3 + 1/R^6 := by
  have rp : 0 < R := by linarith
  have neg (r : ℝ) : -pairEnergy r ≤ (r^6)⁻¹ := by
    unfold pairEnergy
    linarith only [show 0 ≤ (r^12)⁻¹ by positivity]
  rw [show 48/R^3 + 1/R^6 = 2*24*((R^3)⁻¹) + ((R^3)⁻¹)^2 by
    rw [inv_pow, ← pow_mul]; ring]
  refine sum_envelope (fun j => dist (x i) (x j)) _ S (by positivity) (by norm_num) ?_ ?_
  · intro j hj
    rw [inv_pow, ← pow_mul]
    exact (neg _).trans (inv_anti₀ (pow_pos rp 6) (pow_le_pow_left₀ rp.le (far j hj) 6))
  intro T ht j hj hmax
  let r := dist (x i) (x j)
  have h : 8 ≤ r := hr.trans (far j (ht hj))
  have hp : 0 < r := by linarith
  have pk := packing x (x i) T (by norm_num) hp.le sep hmax
  have card : (T.card : ℝ) ≤ 24*r^3 := by
    have h1 : 2*r + 29/40 ≤ (2 + 29/320)*r := by linarith only [h]
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 := pow_pos hp 3
    change (T.card : ℝ) * (29/40)^3 ≤ (2*r+29/40)^3 at pk
    linarith only [h2,h3,pk]
  refine (mul_le_mul_of_nonneg_right (neg r) (sq_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (pow_pos hp 6)]
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg T.card) card 2]

/-- The ball of radius eight around any atom contains a bounded number of
other atoms and already has strictly negative interaction with the centre. -/
lemma local_window (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) :
    let T := (univ.erase i).filter fun a => dist (x i) (x a) ≤ 8
    T.card ≤ 12276 ∧ (∑ k ∈ T, pairEnergy (dist (x i) (x k))) < -3/20 := by
  intro T
  have sep : ∀ a b, a ≠ b → 29/40 ≤ dist (x a) (x b) :=
    fun a b h => (all_pairs x hx a b h).le
  constructor
  · have hp := packing x (x i) T (by norm_num) (by norm_num : (0:ℝ) ≤ 8) sep
      (fun k hk => (mem_filter.mp hk).2)
    have ht : (T.card : ℝ) < 12277 := by linarith only [hp]
    have : T.card < 12277 := by exact_mod_cast ht
    omega
  · let U := (univ.erase i).filter fun a => ¬ dist (x i) (x a) ≤ 8
    let g := fun a => pairEnergy (dist (x i) (x a))
    have hu := far_field x i U (le_refl 8) sep
      (fun k hk => (not_le.mp (mem_filter.mp hk).2).le)
    rw [sum_neg_distrib] at hu
    have he : T.sum g + U.sum g = (univ.erase i).sum g :=
      sum_filter_add_sum_filter_not _ _ _
    have hs : (univ.erase i).sum g ≤ -1/4 := site_upper x hx i j hij
    change -(U.sum g) ≤ _ at hu
    change T.sum g < _
    linarith only [he,hs,hu]
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375187
-- The next four scaling lemmas are from our small-cluster reduction.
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

/-- A bounded packing problem, independent of global optimality and atom count.
The site at the origin and its selected short neighbour are omitted. -/
def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), S.card ≤ 12275 →
    (∀ a ∈ S, 29/40 ≤ ‖a‖ ∧ ‖a‖ ≤ 8) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 29/40 ≤ dist a b) →
    (∑ a ∈ S, -pairEnergy ‖a‖) ≤ 26

/-- Improvement of the dilation quotient in the remaining separation range.
The competitor need not itself be at optimal scale. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n →
    let S := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let A := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, (dist (z p.1) (z p.2) ^ 6)⁻¹
    let B := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
      ∑ p ∈ S, ((dist (z p.1) (z p.2) ^ 6)⁻¹)^2
    ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective x →
      (∀ i j, i ≠ j → 3/4 < dist (x i) (x j)) →
      (∃ i j, i ≠ j ∧ dist (x i) (x j) < 1) →
      A x = 2 * B x →
      (∀ i : Fin n, (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) ≤ -1/4) →
      (∀ i : Fin n,
        (∑ k ∈ (univ.erase i).filter (fun a => dist (x i) (x a) ≤ 8),
          pairEnergy (dist (x i) (x k))) < -3/20) →
      ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧
        4 * B x * B y < (A y)^2

lemma small_repulsion {r : ℝ} (hr : 0 < r) (h : r ≤ 3/4) : 259/10 < pairEnergy r := by
  have inv : ((3/4:ℝ)^6)⁻¹ ≤ (r^6)⁻¹ :=
    inv_anti₀ (pow_pos hr 6) (pow_le_pow_left₀ hr.le h 6)
  have e : (r^12)⁻¹ = ((r^6)⁻¹)^2 := by rw [inv_pow, ← pow_mul]
  unfold pairEnergy
  rw [e]
  nlinarith only [inv, sq_nonneg ((r^6)⁻¹ - ((3/4:ℝ)^6)⁻¹)]

lemma three_quarters (h1 : H1) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) : 3/4 < dist (x i) (x j) := by
  classical
  by_contra! hd
  let T := (univ.erase i).filter (fun a => dist (x i) (x a) ≤ 8)
  let U := T.erase j
  let f := fun a => x i - x a
  have hinj : Function.Injective f := fun a b h => hx.1 (sub_right_inj.mp h)
  have hj : j ∈ T := mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm, mem_univ _⟩, by linarith⟩
  obtain ⟨hcard,hsite⟩ := local_window x hx i j hij
  change T.card ≤ 12276 at hcard
  change (∑ k ∈ T, pairEnergy (dist (x i) (x k))) < -3/20 at hsite
  have size : (U.image f).card ≤ 12275 := by
    rw [card_image_of_injective _ hinj]
    unfold U
    rw [card_erase_of_mem hj]
    omega
  have rad : ∀ a ∈ U.image f, 29/40 ≤ ‖a‖ ∧ ‖a‖ ≤ 8 := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have ht := mem_filter.mp (mem_erase.mp hk).2
    have ne := (mem_erase.mp ht.1).1
    unfold f
    rw [← dist_eq_norm]
    exact ⟨(all_pairs x hx i k ne.symm).le, ht.2⟩
  have sep : ∀ a ∈ U.image f, ∀ b ∈ U.image f, a ≠ b → 29/40 ≤ dist a b := by
    intro a ha b hb hab
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    have ne : k ≠ l := fun h => hab (congrArg f h)
    unfold f
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm]
    exact (all_pairs x hx l k ne.symm).le
  have hw := h1 _ size rad sep
  rw [sum_image hinj.injOn] at hw
  simp only [f, ← dist_eq_norm, sum_neg_distrib] at hw
  rw [← sum_erase_add _ _ hj] at hsite
  unfold U at hw
  linarith only [hw,hsite,small_repulsion (dist_pos.mpr (hx.1.ne hij)) hd]

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R1.H2 := by
  intro h1 h2 n hn x hx i j hij
  by_contra! bad
  have h3 : 3 ≤ n := by omega
  let S := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  let A := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
    ∑ p ∈ S, (dist (z p.1) (z p.2) ^ 6)⁻¹
  let B := fun z : Fin n → EuclideanSpace ℝ (Fin 3) =>
    ∑ p ∈ S, ((dist (z p.1) (z p.2) ^ 6)⁻¹)^2
  have other (k : Fin n) : ∃ l, k ≠ l := by
    by_cases h : k = i
    · exact ⟨j, h.symm ▸ hij⟩
    · exact ⟨i,h⟩
  have site (k : Fin n) : (∑ a ∈ univ.erase k, pairEnergy (dist (x k) (x a))) ≤ -1/4 := by
    obtain ⟨l,hl⟩ := other k
    exact site_upper x hx k l hl
  have localE (k : Fin n) : (∑ a ∈ (univ.erase k).filter (fun b => dist (x k) (x b) ≤ 8),
      pairEnergy (dist (x k) (x a))) < -3/20 := by
    obtain ⟨l,hl⟩ := other k
    exact (local_window x hx k l hl).2
  have hv : A x = 2 * B x := virial x hx h3
  obtain ⟨y,hy,better⟩ := h2 n hn x hx.1 (three_quarters h1 x hx)
    ⟨i,j,hij,bad⟩ hv site localE
  change 4 * B x * B y < (A y)^2 at better
  obtain ⟨_,hb,w,hw,ew⟩ := best_scale y hy h3
  change 0 < B y at hb
  change energy w = -((A y)^2 / B y) / 4 at ew
  have he : energy x = B x - A x := by rw [flat_energy, sum_sub_distrib]
  have hq : 4 * B x < (A y)^2 / B y := (lt_div_iff₀ hb).mpr better
  linarith only [hq,ew,he,hv,hx.2 w hw]

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1
