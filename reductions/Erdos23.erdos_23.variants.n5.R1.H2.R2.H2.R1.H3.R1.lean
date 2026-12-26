import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1

/-!
Write m for the edge count, w for the maximum weight of an independent
set, b for the independence number, and g = m - w - 25 for the gain needed.
We do not assume that a maximum-weight independent set A has size b.

We get |A| ≥ 6, 9 ≤ b ≤ 13 and the following upper bounds on g.

    b     9  10  11  12  13
    g ≤  10   9   8   5   3

For the second moment argument use different affine bounds on a set and
its complement. Each neighborhood is independent, so its weight is bounded
both by w and by the maximum degree times its size. Only a one-variable
inequality at the fourteen possible degrees needs finite checking.

The last two lemmas use the cut score and independent moves from
https://github.com/lefttosolve2/open-math-agents/pull/373853
with a size bound that now depends on A.
-/

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1

open scoped Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    (∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → (∑ x ∈ B, G.degree x) ≤ (∑ x ∈ A, G.degree x)) →
    61 ≤ (∑ x ∈ A, G.degree x) → (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    (∀ v, G.degree v ≤ 13) → (∃ v, 9 ≤ G.degree v) →
    ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ B.card) →
    6 ≤ A.card → A.card ≤ B.card →
    ((B.card = 9 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 35) ∨
     (B.card = 10 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 34) ∨
     (B.card = 11 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 33)) →
    (∀ I : Finset (Fin 25), Disjoint A I → 2 * I.card ≤ 25 - A.card →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a))

open scoped Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    (∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → (∑ x ∈ B, G.degree x) ≤ (∑ x ∈ A, G.degree x)) →
    61 ≤ (∑ x ∈ A, G.degree x) → (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    (∀ v, G.degree v ≤ 13) → (∃ v, 9 ≤ G.degree v) →
    ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ B.card) →
    6 ≤ A.card → A.card ≤ B.card →
    ((B.card = 12 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 30) ∨
     (B.card = 13 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 28)) →
    (∀ I : Finset (Fin 25), Disjoint A I → 2 * I.card ≤ 25 - A.card →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a))

lemma affine_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (k u e s t c : ℕ)
    (deg : ∀ v, G.degree v ≤ 13) (cap : ∀ v, G.degree v ≤ k)
    (wt : ∀ v, (∑ x ∈ G.neighborFinset v, G.degree x) ≤ u + e)
    (line : ∀ d : Fin 14, s * d.val + min u (k * d.val) ≤ d.val ^ 2 + c) :
    s * (∑ x ∈ B, G.degree x) + (2 * t + 1) * (∑ x ∈ Bᶜ, G.degree x) ≤
      B.card * c + (25 - B.card) * (u + t * (t + 1)) + 25 * e := by
  let N := fun v => ∑ x ∈ G.neighborFinset v, G.degree x
  have inside : (∑ v ∈ B, (s * G.degree v + N v)) ≤
      ∑ v ∈ B, (G.degree v ^ 2 + c + e) := by
    refine sum_le_sum fun v _ => ?_
    have a : N v ≤ ∑ _x ∈ G.neighborFinset v, k := sum_le_sum fun x _ => cap x
    rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm] at a
    have b : N v ≤ u + e := wt v
    have h := line ⟨G.degree v, Nat.lt_succ_of_le (deg v)⟩
    change s * G.degree v + min u (k * G.degree v) ≤ G.degree v ^ 2 + c at h
    omega
  have outside : (∑ v ∈ Bᶜ, ((2 * t + 1) * G.degree v + N v)) ≤
      ∑ v ∈ Bᶜ, (G.degree v ^ 2 + (u + t * (t + 1)) + e) := by
    refine sum_le_sum fun v _ => ?_
    have h : N v ≤ u + e := wt v
    have h' : (2 * t + 1) * G.degree v ≤ G.degree v ^ 2 + t * (t + 1) := by
      rcases le_or_gt (G.degree v) t with l | l
      · nlinarith
      · have : t + 1 ≤ G.degree v := l
        nlinarith
    omega
  have total : (∑ v ∈ B, N v) + (∑ v ∈ Bᶜ, N v) =
      (∑ v ∈ B, G.degree v ^ 2) + (∑ v ∈ Bᶜ, G.degree v ^ 2) := by
    rw [sum_add_sum_compl, sum_add_sum_compl]
    exact sum_nbhd_deg G
  have cards : B.card + Bᶜ.card = 25 := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ B
    rw [Fintype.card_fin] at this
    omega
  have slack : B.card * e + Bᶜ.card * e = 25 * e := by rw [← add_mul, cards]
  generalize u + t * (t + 1) = C at outside ⊢
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_compl,
    Fintype.card_fin] at inside outside slack
  omega

set_option maxHeartbeats 800000 in
lemma profile (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A B : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (best : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, G.degree x) ≤ ∑ x ∈ A, G.degree x)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (big : ∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ B.card)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (lower : 61 ≤ ∑ x ∈ A, G.degree x)
    (up : (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card)
    (deg : ∀ v, G.degree v ≤ 13) (high : ∃ v, 9 ≤ G.degree v) :
    6 ≤ A.card ∧
    ((B.card = 9 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 35) ∨
     (B.card = 10 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 34) ∨
     (B.card = 11 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 33) ∨
     (B.card = 12 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 30) ∨
     (B.card = 13 ∧ G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 28)) := by
  have ni (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
    intro x hx y hy xy
    rw [mem_neighborFinset] at hx hy
    exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)
  have wt (v) := best _ (ni v)
  have cap (v) : G.degree v ≤ B.card := by
    simpa only [card_neighborFinset_eq_degree] using big _ (ni v)
  have sum (S : Finset (Fin 25)) :
      (∑ x ∈ S, G.degree x) + (∑ x ∈ Sᶜ, G.degree x) = 2 * G.edgeFinset.card := by
    rw [sum_add_sum_compl, sum_degrees_eq_twice_card_edges]
  constructor
  · by_contra fail
    have bound : (∑ x ∈ A, G.degree x) ≤ ∑ _x ∈ A, 13 := sum_le_sum fun x _ => deg x
    rw [sum_const, smul_eq_mul] at bound
    have a := affine_bound G A 13 65 0 25 6 221 deg deg
      (fun v => (wt v).trans (by omega)) (by decide)
    have := sum A
    omega
  have sz := card_le_univ B
  rw [Fintype.card_fin] at sz
  have bw := best B bi
  have sb := sum B
  obtain ⟨v,hv⟩ := high
  have low := hv.trans (cap v)
  have top : B.card ≤ 13 := by
    have p := affine_bound G B 13 71 (G.edgeFinset.card - 97) 5 11 65 deg deg
      (fun x => (wt x).trans (by omega)) (by decide)
    omega
  have sizes : B.card = 9 ∨ B.card = 10 ∨ B.card = 11 ∨ B.card = 12 ∨ B.card = 13 := by omega
  rcases sizes with h | h | h | h | h
  · left
    refine ⟨h, ?_⟩
    by_contra fail
    have p := affine_bound G B 9 61 (G.edgeFinset.card - 97) 8 8 68 deg
      (fun x => (cap x).trans h.le) (fun x => (wt x).trans (by omega)) (by decide)
    omega
  · right; left
    refine ⟨h, ?_⟩
    by_contra fail
    have p := affine_bound G B 10 62 (G.edgeFinset.card - 97) 11 8 90 deg
      (fun x => (cap x).trans h.le) (fun x => (wt x).trans (by omega)) (by decide)
    omega
  · right; right; left
    refine ⟨h, ?_⟩
    by_contra fail
    have p := affine_bound G B 11 63 (G.edgeFinset.card - 97) 3 9 45 deg
      (fun x => (cap x).trans h.le) (fun x => (wt x).trans (by omega)) (by decide)
    omega
  · right; right; right; left
    refine ⟨h, ?_⟩
    by_contra fail
    have p := affine_bound G B 12 66 (G.edgeFinset.card - 97) 5 9 60 deg
      (fun x => (cap x).trans h.le) (fun x => (wt x).trans (by omega)) (by decide)
    omega
  · right; right; right; right
    refine ⟨h, ?_⟩
    by_contra fail
    have p := affine_bound G B 13 68 (G.edgeFinset.card - 97) 8 10 80 deg
      (fun x => (cap x).trans h.le) (fun x => (wt x).trans (by omega)) (by decide)
    omega

lemma cut_score (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A T : Finset (Fin 25)) (dis : Disjoint A T) :
    (G.edgeFinset.card + (∑ a ∈ A, min (G.neighborFinset a ∩ T).card
      (G.neighborFinset a \ T).card) ≤ 25 + (∑ a ∈ A, G.degree a) +
        (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)) ↔
    G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  have swap : (∑ a ∈ A, (G.neighborFinset a ∩ T).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
      mem_neighborFinset]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]
  have refund : (∑ a ∈ A, min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card) +
      (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← swap, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    omega
  have parts : (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ A).card) + (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) =
      ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset x) (A ∪ T)
    have split : G.neighborFinset x ∩ (A ∪ T) =
        G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ T := by
      ext y
      simp only [mem_inter, mem_union]
      tauto
    rw [split, card_union_of_disjoint
      (dis.mono (inter_subset_right) (inter_subset_right)), card_neighborFinset_eq_degree] at h
    exact h
  omega

lemma independent_gain (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A I : Finset (Fin 25)) (dis : Disjoint A I) (small : 2 * I.card ≤ 25 - A.card)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (win : G.edgeFinset.card ≤ (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
      (∑ x ∈ A, G.degree x) + 25) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  let T := I.filter fun x => 2 * (G.neighborFinset x ∩ A).card < G.degree x
  have sub : T ⊆ I := filter_subset _ _
  refine ⟨T, dis.mono_right sub, (Nat.mul_le_mul_left 2 (card_le_card sub)).trans small, ?_⟩
  have empty : (∑ x ∈ T, (G.neighborFinset x ∩ T).card) = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      ind x (sub hx) y (sub (mem_inter.mp hy).2)
        (by simpa only [mem_neighborFinset] using (mem_inter.mp hy).1)
  have net : (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
      2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) = ∑ x ∈ T, G.degree x := by
    have same : (∑ x ∈ T, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) =
        ∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card) := by
      refine sum_subset sub fun x hx hn => Nat.sub_eq_zero_of_le (le_of_not_gt ?_)
      exact fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [← same, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
  omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1.H3 := by
  classical
  intro small large G _ A tf cn lo hi sparse ind best lower upper deg high
  let independent := fun I : Finset (Fin 25) => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  obtain ⟨B,hB,opt⟩ := exists_max_image (univ.filter independent) Finset.card
    ⟨A, mem_filter.mpr ⟨mem_univ _,ind⟩⟩
  have bi := (mem_filter.mp hB).2
  have big (I) (i : independent I) : I.card ≤ B.card := opt I (mem_filter.mpr ⟨mem_univ _,i⟩)
  obtain ⟨al,choices⟩ := profile G A B tf best bi big lo hi lower upper deg high
  have au := big A ind
  suffices score : ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) by
    obtain ⟨T,hd,hs,h⟩ := score
    exact ⟨T,hd,hs,(cut_score G A T hd).mpr h⟩
  by_contra fail
  have capped : ∀ I : Finset (Fin 25), Disjoint A I → 2 * I.card ≤ 25 - A.card →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card := by
    intro I hd hs hi'
    exact Nat.le_of_not_gt fun h => fail (independent_gain G A I hd hs hi' (by omega))
  apply fail
  specialize small G A tf cn lo hi sparse ind best lower upper deg high B bi big al au
  specialize large G A tf cn lo hi sparse ind best lower upper deg high B bi big al au
  rcases choices with h | h | h | h
  · exact small (.inl h) capped
  · exact small (.inr (.inl h)) capped
  · exact small (.inr (.inr h)) capped
  · exact large h capped

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1
