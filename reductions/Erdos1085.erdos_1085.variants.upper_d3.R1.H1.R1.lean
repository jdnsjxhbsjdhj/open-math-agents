import OMAReductions.R_Erdos1085_erdos_1085_variants_upper_d3_R1
import Mathlib

/-!
# Local unit-distance degrees and large integral spheres

Only configurations in two small balls need a degree estimate. Choose a
ball of maximal occupancy and cover its unit neighborhood by a fixed
number of translates. Deletion on each pair of balls bounds the sum of
degrees out of the chosen ball. Deleting again gives a global edge bound.

For the comparison cube, a shell of radius at most k has at least k³
placements per displacement in a cube of side 2k.
-/

namespace OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R1_H1_R1

open Filter Metric
open scoped Classical

private noncomputable def degree (S : Finset (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (S.filter (fun y => dist x y = 1)).card

private lemma degree_mono {S T : Finset (EuclideanSpace ℝ (Fin 3))} (h : S ⊆ T) (x : (EuclideanSpace ℝ (Fin 3))) :
    degree S x ≤ degree T x := by
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_left _ h))

private lemma peel (S : Finset (EuclideanSpace ℝ (Fin 3))) (D : ℝ)
    (low : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, degree T x ≤ D) :
    ∑ x ∈ S, degree S x ≤ 2 * D * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x, hx, hd⟩ := low S (Finset.Subset.refl _) h
      have ht := ih (S.erase x) (Finset.erase_ssubset hx)
        (fun T hT => low T (hT.trans (Finset.erase_subset _ _)))
      have step (y : (EuclideanSpace ℝ (Fin 3))) :
          degree S y = degree (S.erase x) y + if dist x y = 1 then 1 else 0 := by
        unfold degree
        rw [Finset.filter_erase, dist_comm x y]
        by_cases hy : dist y x = 1
        · have hm : x ∈ S.filter (fun z => dist y z = 1) := Finset.mem_filter.mpr ⟨hx, hy⟩
          rw [if_pos hy, Finset.card_erase_of_mem hm, Nat.cast_sub
            (Finset.card_pos.mpr ⟨_, hm⟩)]
          simp
        · rw [if_neg hy, Finset.erase_eq_of_notMem (by simp [hy]), add_zero]
      have delta : (∑ y ∈ S.erase x, if dist x y = 1 then (1 : ℝ) else 0) ≤ degree S x := by
        rw [← Finset.sum_filter]
        simpa [degree] using degree_mono (Finset.erase_subset x S) x
      rw [← Finset.add_sum_erase _ _ hx, Finset.sum_congr rfl
        (fun y (_ : y ∈ S.erase x) => step y), Finset.sum_add_distrib]
      rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr h),
        Nat.cast_one] at ht
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma count_pairs (S : Finset (EuclideanSpace ℝ (Fin 3))) :
    (unitDistNum S : ℝ) ≤ ∑ x ∈ S, degree S x := by
  let P := (S ×ˢ S).filter (fun p => dist p.1 p.2 = 1)
  have h : unitDistNum S ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun p => (Quot.out p : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    · intro p hp
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
      have e : s((Quot.out p).1, (Quot.out p).2) = p := Quot.out_eq p
      rw [← e] at hm
      simp only [Finset.mk_mem_sym2_iff] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hm, hd⟩
    · intro p _ q _ he
      exact (Quot.out_eq p).symm.trans ((congrArg (Quot.mk _) he).trans (Quot.out_eq q))
  have eq : (P.card : ℝ) = ∑ x ∈ S, degree S x := by
    simp only [P, degree, ← Finset.sum_boole, Finset.sum_product]
  exact (Nat.cast_le.mpr h).trans_eq eq

private lemma local_to_global {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D)
    (C : Finset (EuclideanSpace ℝ (Fin 3))) (cover : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (1 + ρ) ⊆ ⋃ z ∈ C, ball z ρ)
    (S : Finset (EuclideanSpace ℝ (Fin 3))) (hs : S.Nonempty)
    (low : ∀ (a b : (EuclideanSpace ℝ (Fin 3))) (T : Finset (EuclideanSpace ℝ (Fin 3))), T ⊆ S → T.Nonempty →
      (↑T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball a ρ ∪ ball b ρ → ∃ x ∈ T, degree T x ≤ D) :
    ∃ x ∈ S, degree S x ≤ 4 * D * C.card := by
  let part (a : (EuclideanSpace ℝ (Fin 3))) := S.filter (fun x => x ∈ ball a ρ)
  have sub (a : (EuclideanSpace ℝ (Fin 3))) : part a ⊆ S := Finset.filter_subset _ _
  let sizes := Set.range (fun a => (part a).card)
  have bdd : BddAbove sizes := by
    refine ⟨S.card, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Finset.card_le_card (sub a)
  obtain ⟨a, ha⟩ := Nat.sSup_mem (s := sizes) (Set.range_nonempty _) bdd
  have hmax (b : (EuclideanSpace ℝ (Fin 3))) : (part b).card ≤ (part a).card := by
    change (part a).card = sSup sizes at ha
    rw [ha]
    exact le_csSup bdd ⟨b, rfl⟩
  obtain ⟨p, hp⟩ := hs
  have ne : (part a).Nonempty := Finset.card_pos.mp
    ((Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, mem_ball_self hρ⟩⟩).trans_le (hmax p))
  have pair (b : (EuclideanSpace ℝ (Fin 3))) :
      ∑ x ∈ part a, degree (part b) x ≤ 4 * D * (part a).card := by
    let U := part a ∪ part b
    have hu : U ⊆ S := Finset.union_subset (sub a) (sub b)
    have hb : ∑ x ∈ U, degree U x ≤ 2 * D * U.card := by
      apply peel
      intro T hT hne
      apply low a b T (hT.trans hu) hne
      intro x hx
      rcases Finset.mem_union.mp (hT hx) with h | h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
    have hc : (U.card : ℝ) ≤ (part a).card + ((part a).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le (part a) (part b)).trans
        (Nat.add_le_add_left (hmax b) _)
    calc
      _ ≤ ∑ x ∈ part a, degree U x :=
        Finset.sum_le_sum fun x _ => degree_mono Finset.subset_union_right x
      _ ≤ ∑ x ∈ U, degree U x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ 2 * D * U.card := hb
      _ ≤ 2 * D * ((part a).card + ((part a).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have split (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ part a) :
      degree S x ≤ ∑ z ∈ C, degree (part (z + a)) x := by
    let F (z : (EuclideanSpace ℝ (Fin 3))) := (part (z + a)).filter (fun y => dist x y = 1)
    have hs' : S.filter (fun y => dist x y = 1) ⊆ C.biUnion F := by
      intro y hy
      obtain ⟨hys, hd⟩ := Finset.mem_filter.mp hy
      have hm : y - a ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (1 + ρ) := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        have hxa := mem_ball.mp (Finset.mem_filter.mp hx).2
        linarith [dist_triangle y x a, dist_comm y x]
      obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (cover hm)
      have hzy : y ∈ ball (z + a) ρ := by
        rw [mem_ball, ← dist_sub_right y (z + a) a, add_sub_cancel_right]
        exact hz'
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hys, hzy⟩, hd⟩⟩
    unfold degree
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Finset.card_le_card hs').trans Finset.card_biUnion_le)
  obtain ⟨x, hx, hx'⟩ := Finset.exists_le_of_sum_le (f := degree S)
      (g := fun _ => 4 * D * C.card) ne (by
    refine (Finset.sum_le_sum split).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun z (_ : z ∈ C) => pair (z + a))).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring))
  exact ⟨x, sub a hx, hx'⟩

private lemma placements (k r : ℕ) (hr : r ≤ k) (B : Finset (Fin 3 → ℕ))
    (hB : ∀ d ∈ B, ∑ i, d i ^ 2 = r ^ 2) :
    k ^ 3 * B.card ≤ ∑ d ∈ B, ∏ i : Fin 3, (2 * k + 1 - d i) := by
  calc
    _ = ∑ _d ∈ B, k ^ 3 := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hi (i : Fin 3) : k ≤ 2 * k + 1 - d i := by
        have h : d i ^ 2 ≤ r ^ 2 :=
          (Finset.single_le_sum (f := fun j => d j ^ 2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (hB d hd)
        have : d i ≤ r := by nlinarith
        omega
      simpa using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hi i)

private lemma scale (n N : ℕ) (hn : N ^ 3 < n) (hN : 1 ≤ N) :
    ∃ k : ℕ, N ≤ k ∧ n ≤ k ^ 3 ∧ (2 * k + 1) ^ 3 ≤ 125 * n := by
  have ex : ∃ k : ℕ, n ≤ k ^ 3 := ⟨n, Nat.le_self_pow (by decide) _⟩
  let k := Nat.find ex
  have hk : n ≤ k ^ 3 := Nat.find_spec ex
  have hn' : N < k := by
    by_contra! h
    exact hn.not_ge (hk.trans (Nat.pow_le_pow_left h 3))
  have prev : (k - 1) ^ 3 < n :=
    lt_of_not_ge (Nat.find_min ex (show k - 1 < k by omega))
  refine ⟨k, hn'.le, hk, ?_⟩
  calc
    _ ≤ (5 * (k - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = 125 * (k - 1) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

/-- A low-degree point in a configuration supported on two balls of fixed radius. -/
def H1 : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (a b : (EuclideanSpace ℝ (Fin 3))) (S : Finset (EuclideanSpace ℝ (Fin 3))), S.Nonempty → S.card ≤ k ^ 3 →
      (↑S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball a ρ ∪ ball b ρ →
      ∃ x ∈ S, ((S.filter (fun y => dist x y = 1)).card : ℝ) ≤
        A * k * Real.log (Real.log (k : ℝ))

/-- At every large scale there is a rich shell of integral radius. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    ∃ r : ℕ, 0 < r ∧ r ≤ k ∧
      c * k * Real.log (Real.log (k : ℝ)) ≤
        (((Fintype.piFinset fun _ : Fin 3 => Finset.range (r ^ 2 + 1)).filter
          (fun d => ∑ i, d i ^ 2 = r ^ 2)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R1.H1 := by
  rintro ⟨ρ, hρ, A, hA, hlow⟩ ⟨c, hc, hrich⟩
  obtain ⟨C, cover⟩ := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (1 + ρ)).elim_finite_subcover
    (fun z : (EuclideanSpace ℝ (Fin 3)) => ball z ρ) (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self hρ⟩)
  let K := 125 + 8 * A * C.card / c
  have hK : 125 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, by linarith, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlow.and hrich)
  filter_upwards [eventually_gt_atTop ((max 1 N) ^ 3)] with n hn
  intro P hP
  obtain ⟨k, hk, hnk, hsize⟩ := scale n (max 1 N) hn (le_max_left _ _)
  obtain ⟨localBound, r, hr, hrk, hcount⟩ := hN k ((le_max_right _ _).trans hk)
  let D := A * k * Real.log (Real.log (k : ℝ))
  have hD : 0 ≤ D := by
    obtain ⟨x, _, hx⟩ := localBound 0 0 {0} (Finset.singleton_nonempty _)
      (by
        rw [Finset.card_singleton]
        exact le_trans ((le_max_left 1 N).trans hk) (Nat.le_self_pow (by decide) _))
      (by simp [mem_ball_self hρ])
    exact (Nat.cast_nonneg _).trans hx
  have bound : (unitDistNum P : ℝ) ≤ 2 * (4 * D * C.card) * P.card := by
    refine (count_pairs P).trans (peel P _ ?_)
    intro S hS hs
    apply local_to_global hρ hD C cover S hs
    intro a b T ht hne hsub
    exact localBound a b T hne ((Finset.card_le_card (ht.trans hS)).trans
      (hP.le.trans hnk)) hsub
  let B := (Fintype.piFinset fun _ : Fin 3 => Finset.range (r ^ 2 + 1)).filter
    (fun d => ∑ i, d i ^ 2 = r ^ 2)
  have hb : D ≤ (A / c) * B.card := by
    calc
      D = (A / c) * (c * k * Real.log (Real.log (k : ℝ))) := by
        unfold D
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hp : (k : ℝ) ^ 3 * B.card ≤
      (↑(∑ d ∈ B, ∏ i : Fin 3, (2 * k + 1 - d i)) : ℝ) := by
    exact_mod_cast placements k r hrk B (fun _ hd => (Finset.mem_filter.mp hd).2)
  refine ⟨2 * k, r ^ 2, by positivity, Nat.pow_le_pow_left (by omega) _, ?_, ?_⟩
  · have hside : ((↑(2 * k : ℕ) : ℝ) + 1) ^ 3 ≤ 125 * n := by exact_mod_cast hsize
    exact hside.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  · rw [hP] at bound
    have hn' : (n : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hnk
    calc
      (unitDistNum P : ℝ) ≤ 2 * (4 * D * C.card) * n := bound
      _ ≤ 2 * (4 * (A / c * B.card) * C.card) * (k : ℝ) ^ 3 := by gcongr
      _ = (8 * A * C.card / c) * ((k : ℝ) ^ 3 * B.card) := by ring
      _ ≤ K * (↑(∑ d ∈ B, ∏ i : Fin 3, (2 * k + 1 - d i)) : ℝ) := by
        have : 8 * A * C.card / c ≤ K := le_add_of_nonneg_left (by norm_num)
        gcongr

end OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R1_H1_R1
