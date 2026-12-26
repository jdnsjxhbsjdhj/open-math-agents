import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R2

-- Credit: @longvvy

/-!
Integer lifts as in B. Green, arXiv:math/0304183, and the projection argument
of Q. Li, arXiv:2612.34536, §2. Instead of counting all sets we count small
witnesses. Maximising the difference count subject to a lower bound on
expansion gives a dense graph after deleting a few exceptional points.
-/

namespace CyclicWitness

noncomputable section

open Finset Module
open scoped Pointwise RealInnerProductSpace

private def holes (T D : Finset ℝ) (x : ℝ) :=
  T.filter fun y => x - y ∉ D

private lemma many_new {X T D E : Finset ℝ} {L : ℕ}
    (hL : 0 < L) (hX : X.card = 128 * L)
    (hbad : ∀ x ∈ X, T.card < 16 * (holes T D x).card)
    (hE : 32 * E.card ≤ T.card) :
    ∃ y ∈ T, 4 * L < (X.filter fun x => x - y ∉ D ∪ E).card := by
  by_contra! h
  have hx (x : ℝ) (hx : x ∈ X) : T.card < 32 * (holes T (D ∪ E) x).card := by
    have hsub : holes T D x ⊆ holes T (D ∪ E) x ∪ E.image (fun z => x - z) := by
      intro y hy
      obtain ⟨hy, hd⟩ := mem_filter.mp hy
      by_cases he : x - y ∈ E
      · exact mem_union_right _ (mem_image.mpr ⟨_, he, sub_sub_cancel x y⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, by simp [hd, he]⟩)
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le) _))
    have := hbad x hx
    omega
  have htot : (∑ x ∈ X, (holes T (D ∪ E) x).card) ≤ T.card * (4 * L) := by
    simp only [holes, card_filter] at h ⊢
    rw [sum_comm]
    exact (sum_le_sum h).trans_eq (by simp)
  have hlt := sum_lt_sum_of_nonempty (show X.Nonempty from card_pos.mp (by omega)) hx
  rw [← mul_sum, sum_const, smul_eq_mul, hX] at hlt
  nlinarith

private lemma grow {X T D : Finset ℝ} {L : ℕ}
    (hL : 0 < L) (hX : X.card = 128 * L)
    (hbig : 32 * (128 * L) ^ 2 ≤ T.card)
    (hbad : ∀ x ∈ X, T.card < 16 * (holes T D x).card)
    (j : ℕ) (hj : j ≤ 128 * L) :
    ∃ Y ⊆ T, Y.card ≤ j ∧ 4 * L * j ≤ ((X - Y) \ D).card := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ j ih =>
    obtain ⟨Y, hY, hc, hd⟩ := ih (by omega)
    let E := (X - Y) \ D
    have he : 32 * E.card ≤ T.card := by
      refine le_trans (Nat.mul_le_mul_left 32 ?_) hbig
      exact (card_le_card sdiff_subset).trans (card_sub_le.trans
        (by rw [sq, hX]; exact Nat.mul_le_mul_left _ (by omega)))
    obtain ⟨y, hy, ht⟩ := many_new hL hX hbad he
    let Z := (X.filter fun x => x - y ∉ D ∪ E).image (fun x => x - y)
    have hz : 4 * L < Z.card := by
      rwa [show Z.card = _ from card_image_of_injective _ (sub_left_injective (b := y))]
    have hdis : Disjoint Z E := by
      apply disjoint_left.mpr
      intro z hz he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2 (mem_union_right _ he)
    have hsub : Z ∪ E ⊆ (X - insert y Y) \ D := by
      intro z h
      rcases mem_union.mp h with h|h
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        obtain ⟨hx, hn⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨mem_sub.mpr ⟨x, hx, y, mem_insert_self .., rfl⟩,
          fun hh => hn (mem_union_left _ hh)⟩
      · obtain ⟨ht, hd⟩ := mem_sdiff.mp h
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp ht
        exact mem_sdiff.mpr ⟨mem_sub.mpr ⟨u, hu, v, mem_insert_of_mem hv, rfl⟩, hd⟩
    refine ⟨insert y Y, insert_subset hy hY, (card_insert_le ..).trans (by omega), ?_⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis] at hle
    change 4 * L * j ≤ E.card at hd
    rw [Nat.mul_succ]
    omega

private def best (L : ℕ) (T : Finset ℝ) : Finset ℝ :=
  Classical.choose (exists_max_image
    (T.powerset.filter fun U => L * U.card ≤ (U - U).card)
    (fun U => (U - U).card) ⟨∅, by simp⟩)

private lemma spec (L : ℕ) (T : Finset ℝ) :
    best L T ⊆ T ∧ L * (best L T).card ≤ (best L T - best L T).card ∧
    ∀ U ⊆ T, L * U.card ≤ (U - U).card →
      (U - U).card ≤ (best L T - best L T).card := by
  have h := Classical.choose_spec (exists_max_image
    (T.powerset.filter fun U => L * U.card ≤ (U - U).card)
    (fun U => (U - U).card) ⟨∅, by simp⟩)
  obtain ⟨hs, he⟩ := mem_filter.mp h.1
  exact ⟨mem_powerset.mp hs, he, fun U hu hb =>
    h.2 U (mem_filter.mpr ⟨mem_powerset.mpr hu, hb⟩)⟩

private lemma saturation {T B : Finset ℝ} {L : ℕ} (hB : B ⊆ T) :
    ((B - B) \ (best L T - best L T)).card ≤ L * B.card := by
  let U := best L T
  obtain ⟨hu, he, hm⟩ := spec L T
  let F := (B - B) \ (U - U)
  have hs : (U - U) ∪ F ⊆ (U ∪ B) - (U ∪ B) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
      exact mem_sub.mpr ⟨_, mem_union_left _ hx, _, mem_union_left _ hy, rfl⟩
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp (mem_sdiff.mp h).1
      exact mem_sub.mpr ⟨_, mem_union_right _ hx, _, mem_union_right _ hy, rfl⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h hf => (mem_sdiff.mp hf).2 h)] at hc
  change F.card ≤ _
  by_contra! h
  have hle : L * (U ∪ B).card ≤ ((U ∪ B) - (U ∪ B)).card :=
    calc
      _ ≤ L * (U.card + B.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ ≤ _ := by rw [mul_add]; exact (Nat.add_le_add he h.le).trans hc
  have := hm _ (union_subset hu hB) hle
  exact this.not_gt (lt_of_lt_of_le (Nat.lt_add_of_pos_right (show 0 < F.card by omega)) hc)

private lemma prune {T : Finset ℝ} {L : ℕ} (hL : 0 < L)
    (hbig : 32 * (128 * L) ^ 2 ≤ T.card) :
    ∃ V ⊆ T, T.card ≤ V.card + 128 * L ∧
      ∀ x ∈ V, 16 * (holes V (best L T - best L T) x).card ≤ T.card := by
  let D := best L T - best L T
  let B := T.filter fun x => T.card < 16 * (holes T D x).card
  have hb : B.card < 128 * L := by
    by_contra! h
    obtain ⟨X,hx,hc⟩ := exists_subset_card_eq h
    obtain ⟨Y,hy,hcy,hd⟩ := grow hL hc hbig (fun x h => (mem_filter.mp (hx h)).2) _ le_rfl
    have hs : (X - Y) \ D ⊆ ((X ∪ Y) - (X ∪ Y)) \ D := by
      intro z hz
      obtain ⟨h, hn⟩ := mem_sdiff.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
      exact mem_sdiff.mpr ⟨mem_sub.mpr ⟨_, mem_union_left _ hx, _, mem_union_right _ hy, rfl⟩, hn⟩
    have ht : X ⊆ T := hx.trans (filter_subset ..)
    have hu := (hd.trans (card_le_card hs)).trans (saturation (L := L) (union_subset ht hy))
    have hv := hu.trans (Nat.mul_le_mul_left _ (card_union_le ..))
    nlinarith
  refine ⟨T \ B, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset (show B ⊆ T from filter_subset ..)]
    omega
  intro x hx
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hx
  have hs : holes (T \ B) D x ⊆ holes T D x := filter_subset_filter _ sdiff_subset
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans
    (le_of_not_gt fun h => hn (mem_filter.mpr ⟨ht, h⟩))

private lemma triples {L : ℕ} {V : Finset ℝ}
    (h : L ^ 2 < (best L V - best L V).card) (x : ℝ) (hx : x ∈ V) :
    ∃ a ∈ best L V, ∃ b ∈ best L V, ∃ c ∈ best L V, a - b + c = x := by
  let U := best L V
  have hl : L < U.card := by
    by_contra! he
    exact h.not_ge (card_sub_le.trans (by rw [sq]; exact Nat.mul_le_mul he he))
  by_contra! hn
  let F := U.image fun c => x - c
  have hd : Disjoint (U - U) F := by
    refine disjoint_left.mpr ?_
    intro z hz hf
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hf
    obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp hz
    exact hn a ha b hb c hc (eq_sub_iff_add_eq.mp he)
  have hs : (U - U) ∪ F ⊆ insert x U - insert x U := by
    refine union_subset (sub_subset_sub (subset_insert ..) (subset_insert ..)) ?_
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact mem_sub.mpr ⟨_, mem_insert_self .., _, mem_insert_of_mem hc, rfl⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, show F.card = U.card from
    card_image_of_injective _ sub_right_injective] at hc
  obtain ⟨hu, he, hm⟩ := spec L V
  have hb : L * (insert x U).card ≤ (insert x U - insert x U).card :=
    (Nat.mul_le_mul_left L (card_insert_le ..)).trans (by
      rw [Nat.mul_succ]; exact (Nat.add_le_add he hl.le).trans hc)
  have := hm _ (insert_subset hx hu) hb
  exact this.not_gt (lt_of_lt_of_le (Nat.lt_add_of_pos_right (show 0 < U.card by omega)) hc)

private lemma dense_size {V D : Finset ℝ} (hv : 0 < V.card)
    (hd : ∀ x ∈ V, 8 * (holes V D x).card ≤ V.card) : V.card ≤ 2 * D.card := by
  obtain ⟨x,hx⟩ := card_pos.mp hv
  have hs : V ⊆ holes V D x ∪ D.image (fun z => x - z) := by
    intro y hy
    by_cases he : x - y ∈ D
    · exact mem_union_right _ (mem_image.mpr ⟨_, he, sub_sub_cancel x y⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,he⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have := hd x hx
  omega

private lemma extract {L k : ℕ} (hL : 0 < L) (hk : 64 * (128 * L) ^ 2 ≤ k)
    (j : ℕ) (T : Finset ℝ) (ht : k + 2 * (128 * L) * j ≤ 2 * T.card)
    (hm : (best L T - best L T).card < 2 ^ j) :
    ∃ V ⊆ T, ∃ D : Finset ℝ, k ≤ 2 * V.card ∧ V.card ≤ 2 * D.card ∧
      D.card ≤ 2 * (best L V - best L V).card ∧
      (∀ x ∈ V, 8 * (holes V D x).card ≤ V.card) ∧
      (∀ z ∈ D, -z ∈ D) := by
  induction j generalizing T with
  | zero =>
    have hb : 32 * (128 * L) ^ 2 ≤ T.card := by omega
    obtain ⟨V,_,hc,hd⟩ := prune hL hb
    have hi : 256 * L ≤ T.card := by nlinarith
    have h := dense_size (V := V) (D := best L T - best L T)
      (by omega) (fun x hx => by have := hd x hx; omega)
    rw [pow_zero] at hm
    omega
  | succ j ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨V,hv,hc,hd⟩ := prune hL (T := T) (by omega)
    have hi : 256 * L ≤ T.card := by nlinarith
    have hd' : ∀ x ∈ V, 8 * (holes V (best L T - best L T) x).card ≤ V.card :=
      fun x hx => by have := hd x hx; omega
    by_cases he : (best L T - best L T).card ≤ 2 * (best L V - best L V).card
    · refine ⟨V,hv,_,by omega,dense_size (by omega) hd',he,hd',?_⟩
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
      exact mem_sub.mpr ⟨_,hy,_,hx,(neg_sub ..).symm⟩
    rw [pow_succ] at hm
    obtain ⟨W,hw,h⟩ := ih V (by omega) (by omega)
    exact ⟨W,hw.trans hv,h⟩

section Energy

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {f : I → EuclideanSpace ℝ X}

private lemma bessel (hf : Orthonormal ℝ f) (S : Finset X) :
    ∑ i, (∑ x ∈ S, f i x) ^ 2 ≤ (S.card : ℝ) := by
  let v : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x => if x ∈ S then (1 : ℝ) else 0)
  have h := hf.sum_inner_products_le (s := univ) v
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [PiLp.inner_apply, Real.norm_eq_abs, sq_abs, v, apply_ite,
    Real.inner_apply, mul_ite, sum_ite_mem] using h

private lemma pair_bound (a b : ℝ) : (a - b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith [sq_nonneg (a+b)]

private def energy (f : I → EuclideanSpace ℝ X) (p : X × X) :=
  ∑ i, (f i p.1 - f i p.2) ^ 2

private lemma fiber_bound (hf : Orthonormal ℝ f) (S : Finset (X × X))
    (h₁ : Set.InjOn Prod.fst (S : Set (X × X)))
    (h₂ : Set.InjOn Prod.snd (S : Set (X × X)))
    (he : ∀ p ∈ S, ∀ q ∈ S, ∀ i, f i p.1 - f i p.2 = f i q.1 - f i q.2) :
    ∑ p ∈ S, energy f p ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have ha := bessel hf (S.image Prod.fst)
  have hb := bessel hf (S.image Prod.snd)
  simp_rw [sum_image h₁, card_image_of_injOn h₁] at ha
  simp_rw [sum_image h₂, card_image_of_injOn h₂] at hb
  have hr : ∑ i, (∑ p ∈ S, (f i p.1 - f i p.2))^2 ≤ 4 * (S.card : ℝ) := by
    simp_rw [sum_sub_distrib]
    refine (sum_le_sum (fun i _ => pair_bound _ _)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  have hc (i : I) : ∑ p ∈ S, (f i p.1 - f i p.2) =
      S.card * (f i q.1 - f i q.2) := by
    rw [sum_congr rfl (fun p hp => he p hp q hq i), sum_const, nsmul_eq_mul]
  simp_rw [hc, mul_pow, ← mul_sum] at hr
  rw [sum_congr rfl (show ∀ p ∈ S, energy f p = energy f q from
    fun p hp => sum_congr rfl (fun i _ => congrArg (· ^ 2) (he p hp q hq i))),
    sum_const, nsmul_eq_mul]
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,hq⟩)
  apply le_of_mul_le_mul_left _ hp
  unfold energy
  rw [← mul_assoc, ← sq, mul_comm _ (4 : ℝ)]
  exact hr

private def edges (a : X → ℝ) (D : Finset ℝ) :=
  (univ : Finset (X × X)).filter fun p => a p.1 - a p.2 ∈ D

private lemma upper (hf : Orthonormal ℝ f) (a : X → ℝ) (ha : Function.Injective a)
    (D : Finset ℝ) (hr : ∀ x y z w, a x - a y = a z - a w →
      ∀ i, f i x - f i y = f i z - f i w) :
    ∑ p ∈ edges a D, energy f p ≤ 4 * (D.card : ℝ) := by
  let g := fun p : X × X => a p.1 - a p.2
  have hs : ∀ p ∈ edges a D, g p ∈ D := fun _ h => (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to hs]
  refine (sum_le_sum (g := fun _ => (4 : ℝ)) ?_).trans_eq (by simp [mul_comm])
  intro d _
  let S := (edges a D).filter (fun p => g p = d)
  have he (p : X × X) (hp : p ∈ S) (q : X × X) (hq : q ∈ S) :
      a p.1 - a p.2 = a q.1 - a q.2 :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  refine fiber_bound hf S ?_ ?_ (fun p hp q hq => hr _ _ _ _ (he p hp q hq))
  · intro p hp q hq h
    have hh := he p hp q hq
    rw [h] at hh
    exact Prod.ext h (ha (sub_right_injective hh))
  · intro p hp q hq h
    have hh := he p hp q hq
    rw [h] at hh
    exact Prod.ext (ha (sub_left_injective hh)) h

omit [DecidableEq X] in
private lemma full_energy (u : X → ℝ) :
    (∑ p : X × X, (u p.1 - u p.2)^2) =
      2 * Fintype.card X * (∑ x, u x ^ 2) - 2 * (∑ x, u x)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

omit [DecidableEq X] in
private lemma loss (a : X → ℝ) (D : Finset ℝ) (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x, 8 * (univ.filter fun y => a x - a y ∉ D).card ≤ Fintype.card X)
    (u : X → ℝ) (hu : ∑ x, u x ^ 2 = 1) :
    (∑ p : X × X with a p.1 - a p.2 ∉ D, (u p.1 - u p.2)^2) ≤ (Fintype.card X : ℝ) := by
  let S := (univ : Finset (X × X)).filter fun p => a p.1 - a p.2 ∉ D
  have h : (∑ p ∈ S, u p.1 ^ 2) ≤ (Fintype.card X : ℝ) / 8 := by
    unfold S
    rw [sum_filter, Fintype.sum_prod_type]
    refine (sum_le_sum (g := fun x => (Fintype.card X : ℝ) / 8 * u x ^ 2) ?_).trans_eq
      (by rw [← mul_sum, hu, mul_one])
    intro x _
    simp only [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), mul_comm]
    exact_mod_cast hd x
  have hs' (p : X × X) (hp : p ∈ S) : p.swap ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun hh => (mem_filter.mp hp).2 ?_⟩
    simpa using hs _ hh
  have hswap : ∑ p ∈ S, u p.2 ^ 2 = ∑ p ∈ S, u p.1 ^ 2 :=
    sum_bij (fun p _ => p.swap) hs' (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => ⟨_, hs' p hp, rfl⟩) (fun _ _ => rfl)
  refine (sum_le_sum (s := S) fun p _ => pair_bound (u p.1) (u p.2)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hswap]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

private lemma rank_bound (hf : Orthonormal ℝ f) (a : X → ℝ) (ha : Function.Injective a)
    (D : Finset ℝ) (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x, 8 * (univ.filter fun y => a x - a y ∉ D).card ≤ Fintype.card X)
    (hr : ∀ x y z w, a x - a y = a z - a w →
      ∀ i, f i x - f i y = f i z - f i w) :
    Fintype.card X * Fintype.card I ≤ 4 * D.card + 2 * Fintype.card X := by
  have h (i : I) : (Fintype.card X : ℝ) - 2 * (∑ x, f i x)^2 ≤
      ∑ p ∈ edges a D, (f i p.1 - f i p.2)^2 := by
    have hu : ∑ x, f i x ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hf.norm_eq_one i, one_pow]
    have ht := sum_filter_add_sum_filter_not (univ : Finset (X × X))
      (fun p => a p.1 - a p.2 ∈ D) (fun p => (f i p.1 - f i p.2)^2)
    rw [full_energy (fun x => f i x), hu] at ht
    unfold edges
    linarith [loss a D hs hd _ hu]
  have hb := bessel hf univ
  rw [card_univ] at hb
  have hu := upper hf a ha D hr
  unfold energy at hu
  rw [sum_comm] at hu
  have ht := (sum_le_sum (s := univ) (fun i _ => h i)).trans hu
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at ht
  have he : (Fintype.card X : ℝ) * Fintype.card I ≤ 4 * D.card + 2 * (Fintype.card X : ℝ) := by
    linarith
  exact_mod_cast he

end Energy

/- A list of at most s linear equations cuts out the same subspace.
   In a d-dimensional subspace, at most d coordinates are needed. -/
section Encode

variable {s : ℕ}

private lemma compress {A : Type} (g : A → (Fin s → ℝ) →ₗ[ℝ] ℝ) (P : A → Prop)
    (W : Submodule ℝ (Fin s → ℝ)) (n : ℕ) (hn : finrank ℝ W ≤ n) :
    ∃ c : Fin n → Option A, (∀ i a, c i = some a → P a) ∧
      ∀ v ∈ W, (∀ i a, c i = some a → g a v = 0) → ∀ a, P a → g a v = 0 := by
  induction n generalizing W with
  | zero =>
    refine ⟨fun _ => none, by simp, fun v hv _ a _ => ?_⟩
    have hh : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hh, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  | succ n ih =>
    by_cases he : ∀ v ∈ W, ∀ a, P a → g a v = 0
    · exact ⟨fun _ => none, by simp, fun v hv _ => he v hv⟩
    push Not at he
    obtain ⟨v,hv,a,ha,hne⟩ := he
    have hl : W ⊓ LinearMap.ker (g a) < W :=
      lt_of_le_not_ge inf_le_left fun h => hne (LinearMap.mem_ker.mp ((h hv).2))
    have := Submodule.finrank_lt_finrank_of_lt hl
    obtain ⟨c,hc,hg⟩ := ih _ (by omega : finrank ℝ ↥(W ⊓ LinearMap.ker (g a)) ≤ n)
    refine ⟨Fin.cons (some a) c, ?_, ?_⟩
    · intro i b h
      cases i using Fin.cases with
      | zero => simp at h; exact h ▸ ha
      | succ i => exact hc i b (by simpa using h)
    · intro u hu h
      exact hg u ⟨hu, LinearMap.mem_ker.mpr (h 0 a (by simp))⟩
        fun i b hb => h i.succ b (by simpa using hb)

private lemma grid {A : Type} [Fintype A] (e : A → ℝ) (he : Function.Injective e)
    (S : Finset (Fin s → A)) (W : Submodule ℝ (Fin s → ℝ))
    (hw : ∀ u ∈ S, (e ∘ u) ∈ W) :
    S.card ≤ (Fintype.card A + 1) ^ finrank ℝ W := by
  classical
  obtain ⟨c,_,hc⟩ := compress (fun i : Fin s => LinearMap.proj i) (fun _ => True)
    W _ le_rfl
  let F := fun (u : ↥S) i => (c i).map u.val
  have hin : Function.Injective F := by
    intro u v h
    have hv := hc _ (W.sub_mem (hw u u.property) (hw v v.property))
    have hz : ∀ i a, c i = some a →
        (LinearMap.proj a : (Fin s → ℝ) →ₗ[ℝ] ℝ) ((e ∘ u.val) - (e ∘ v.val)) = 0 := by
      intro i a hi
      have hh := congrFun h i
      simp [F, hi] at hh
      change e (u.val a) - e (v.val a) = 0
      rw [hh, sub_self]
    apply Subtype.ext
    funext i
    exact he (sub_eq_zero.mp (hv hz i trivial))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F hin

private abbrev Tri (s : ℕ) := Fin s × Fin s × Fin s
private abbrev Reln (s : ℕ) := Tri s × Tri s × Tri s × Tri s

private def form (p : Tri s) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  let f := fun i : Fin s => (LinearMap.proj i : (Fin s → ℝ) →ₗ[ℝ] ℝ)
  f p.1 - f p.2.1 + f p.2.2

private def row (p : Reln s) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  form p.1 - form p.2.1 - (form p.2.2.1 - form p.2.2.2)

private def space (u : Fin s → ℝ) : Submodule ℝ (Fin s → ℝ) :=
  ⨅ p : Reln s, ⨅ (_ : row p u = 0), LinearMap.ker (row p)

private lemma in_space {u v : Fin s → ℝ} :
    v ∈ space u ↔ ∀ p, row p u = 0 → row p v = 0 := by
  simp [space, Submodule.mem_iInf]

private lemma count_grid {A : Type} [Fintype A] (e : A → ℝ) (he : Function.Injective e)
    (S : Finset (Fin s → A)) (d : ℕ)
    (hd : ∀ u ∈ S, finrank ℝ (space (e ∘ u)) ≤ d) :
    S.card ≤ (s^12 + 1)^s * (Fintype.card A + 1)^d := by
  classical
  have hcode (u : Fin s → A) :
      ∃ c : Fin s → Option (Reln s), (∀ i a, c i = some a → row a (e ∘ u) = 0) ∧
        ∀ v, (∀ i a, c i = some a → row a v = 0) → v ∈ space (e ∘ u) := by
    obtain ⟨c,hc,h⟩ := compress row (fun a => row a (e ∘ u) = 0) ⊤ s (by simp)
    exact ⟨c,hc,fun v hv => in_space.mpr (h v Submodule.mem_top hv)⟩
  choose c hc hh using hcode
  have hf (b) (hb : b ∈ S.image c) :
      (S.filter fun u => c u = b).card ≤ (Fintype.card A + 1)^d := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    refine le_trans (grid e he _ (space (e ∘ u)) ?_) (Nat.pow_le_pow_right (by omega) (hd u hu))
    intro v hv
    apply hh u
    rw [← (mem_filter.mp hv).2]
    exact hc v
  refine (S.card_le_mul_card_image _ hf).trans ?_
  rw [mul_comm]
  apply Nat.mul_le_mul_right
  refine (card_le_univ _).trans ?_
  simp [Reln, Tri]
  exact le_of_eq (by ring)

end Encode

private lemma equal_form {s : ℕ} {u v : Fin s → ℝ} (hv : v ∈ space u)
    (p q : Tri s) (he : form p u = form q u) : form p v = form q v := by
  have h := in_space.mp hv (p,q,p,p)
  simpa [row, he, sub_eq_zero] using h

private lemma dimension {s : ℕ} (u : Fin s → ℝ) (V D : Finset ℝ)
    (hu : ∀ i, u i ∈ V) (ht : ∀ x ∈ V, ∃ p : Tri s, form p u = x)
    (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x ∈ V, 8 * (holes V D x).card ≤ V.card) :
    V.card * finrank ℝ (space u) ≤ 4 * D.card + 2 * V.card := by
  classical
  choose t h using fun x : ↥V => ht x x.property
  let F : space u →ₗ[ℝ] EuclideanSpace ℝ ↥V :=
    (WithLp.linearEquiv 2 ℝ (↥V → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun x => (form (t x)).comp (space u).subtype)
  have hi : Function.Injective F := by
    intro v w he
    apply Subtype.ext
    funext i
    let x : ↥V := ⟨u i,hu i⟩
    have hx : form (t x) u = form (i,i,i) u := by rw [h]; simp [form, x]
    have heq : form (t x) v.val = form (t x) w.val :=
      congrArg (fun z : EuclideanSpace ℝ ↥V => z x) he
    rw [equal_form v.property _ _ hx, equal_form w.property _ _ hx] at heq
    simpa [form] using heq
  let W := LinearMap.range F
  let b := stdOrthonormalBasis ℝ W
  let f := W.subtypeₗᵢ ∘ b
  have hf : Orthonormal ℝ f := W.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hr (x y z w : ↥V) (he : x.val - y.val = z.val - w.val) (i) :
      f i x - f i y = f i z - f i w := by
    obtain ⟨v,hv⟩ := (b i).property
    have he' : row (t x,t y,t z,t w) u = 0 := by simp [row, h, he]
    have hh := in_space.mp v.property _ he'
    change (b i).val x - (b i).val y = (b i).val z - (b i).val w
    rw [← hv]
    exact sub_eq_zero.mp hh
  have hdr (x : ↥V) :
      8 * (univ.filter fun y : ↥V => x.val - y.val ∉ D).card ≤ Fintype.card ↥V := by
    rw [Fintype.card_coe]
    refine le_trans (Nat.mul_le_mul_left 8 ?_) (hd x x.property)
    exact card_le_card_of_injOn Subtype.val
      (fun y hy => mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩)
      Subtype.val_injective.injOn
  have hh := rank_bound hf Subtype.val Subtype.val_injective D hs hdr hr
  simpa only [Fintype.card_coe, Fintype.card_fin, W, LinearMap.finrank_range_of_inj hi] using hh

section Witness

variable {A : Type} [Fintype A] [DecidableEq A]

private def support {s : ℕ} (e : A → ℝ) (u : Fin s → A) :=
  univ.image (e ∘ u)

private def candidates (e : A → ℝ) (k r s m : ℕ) : Finset (Fin s → A) :=
  univ.filter fun u =>
    k ≤ 8 * m ∧ 1024 * r * s ≤ m ∧
    (support e u - support e u).card = m ∧
    k * finrank ℝ (space (e ∘ u)) ≤ 32 * m

omit [DecidableEq A] in
private lemma witness (e : A → ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r)
    (hb : 64 * (128 * (1024 * r)) ^ 2 ≤ k)
    (T : Finset ℝ) (hT : T.card = k) (he : ∀ x ∈ T, ∃ a, e a = x) :
    ∃ s ≤ k, ∃ m ≤ k * k, ∃ u ∈ candidates e k r s m, support e u ⊆ T := by
  let L := 1024 * r
  have ht : k + 2 * (128 * L) * (r + r + 1) ≤ 2 * T.card := by
    rw [hT]
    have h : 2 * (128 * L) * (r+r+1) ≤ k := by
      unfold L
      nlinarith
    omega
  have hm : (best L T - best L T).card < 2 ^ (r+r+1) := by
    have h := card_le_card (spec L T).1
    refine lt_of_le_of_lt (card_sub_le.trans (Nat.mul_le_mul h h)) ?_
    rw [hT,hk,pow_succ,pow_add]
    have : 0 < 2 ^ r * 2 ^ r := by positivity
    omega
  obtain ⟨V,hv,D,hn,hd,hc,hh,hs⟩ := extract (L := L) (by unfold L; omega) hb _ T ht hm
  let U := best L V
  obtain ⟨hu,hb',_⟩ := spec L V
  have huT : U ⊆ T := hu.trans hv
  have huc : U.card ≤ k := (card_le_card huT).trans_eq hT
  choose g hg using fun x : ↥U => he x (huT x.property)
  let u := g ∘ U.equivFin.symm
  have hmem (i) : e (u i) ∈ U := by
    unfold u
    rw [Function.comp_apply, hg]
    exact Subtype.property _
  have honto (x) (hx : x ∈ U) : ∃ i, (e ∘ u) i = x :=
    ⟨U.equivFin ⟨x,hx⟩, by simp [u,hg]⟩
  have hsup : support e u = U := by
    ext x
    simp only [support,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ hmem i, honto x⟩
  have hm' : k ≤ 8 * (U - U).card := by unfold U; omega
  have hl : L ^ 2 < (U - U).card := by
    have : 64 * (128 * L) ^ 2 ≤ k := hb
    have : 0 < L := by unfold L; omega
    nlinarith
  have ht' : ∀ x ∈ V, ∃ p : Tri U.card, form p (e ∘ u) = x := by
    intro x hx
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := triples hl x hx
    obtain ⟨i,hi⟩ := honto a ha
    obtain ⟨j,hj⟩ := honto b hb
    obtain ⟨l,hl⟩ := honto c hc
    refine ⟨(i,j,l), ?_⟩
    change (e ∘ u) i - (e ∘ u) j + (e ∘ u) l = x
    rw [hi,hj,hl,h]
  have hd' := dimension (e ∘ u) V D (fun i => hu (hmem i)) ht' hs hh
  refine ⟨U.card,huc,(U - U).card,card_sub_le.trans (Nat.mul_le_mul huc huc),
    u,mem_filter.mpr ⟨mem_univ _,hm',hb',by rw [hsup],?_⟩,by rw [hsup]; exact huT⟩
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [mul_assoc]
  change D.card ≤ 2 * (U - U).card at hc
  omega

private lemma budget {r k q s m : ℕ}
    (hr : 1 ≤ r) (hq : 4096 * q ≤ k)
    (hm : k ≤ 8 * m) (hl : 1024 * r * s ≤ m)
    (hb : 1024 * r ≤ k) :
    8 * ((r + 1 + (r + r + 1) + 1) + ((r * 12 + 1) * s + q * (32 * m / k)) + 1) ≤ m := by
  have ha := Nat.div_mul_le_self (32 * m) k
  have hb' := Nat.mul_le_mul_left (32 * m / k) hq
  rw [← mul_assoc, mul_comm _ 4096, mul_assoc, mul_comm (32 * m / k) q] at hb'
  have ht : s ≤ r * s := by simpa using Nat.mul_le_mul_right s hr
  rw [mul_assoc] at hl
  rw [add_mul, one_mul, mul_comm r 12, mul_assoc]
  omega

private def fixed (P : Finset A) (b : Bool) : Finset (Finset A) :=
  univ.filter fun W => ∀ x ∈ P, (x ∈ W ↔ b = true)

private lemma fixed_card (P : Finset A) (b : Bool) :
    (fixed P b).card * 2 ^ P.card ≤ 2 ^ Fintype.card A := by
  have h : (fixed P b).card ≤ (univ \ P).powerset.card := by
    refine card_le_card_of_injOn (fun W => W \ P) ?_ ?_
    · exact fun W _ => mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    intro W hw V hv he
    ext x
    by_cases hx : x ∈ P
    · exact ((mem_filter.mp hw).2 x hx).trans ((mem_filter.mp hv).2 x hx).symm
    · have hh : x ∈ W \ P ↔ x ∈ V \ P := by rw [show W \ P = V \ P from he]
      simpa [hx] using hh
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [card_powerset, ← pow_add, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

private lemma union_card {B C : Type} [DecidableEq C]
    (S : Finset B) (F : B → Finset C) (p t n : ℕ) (hc : S.card ≤ 2 ^ t)
    (h : ∀ b ∈ S, (F b).card * 2 ^ (p + t) ≤ n) :
    (S.biUnion F).card * 2 ^ p ≤ n := by
  apply le_of_mul_le_mul_right _ (show 0 < 2^t by positivity)
  rw [mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm n]
  exact Nat.mul_le_mul_right _ hc

private def forbidden (e : A → ℝ) (P : Finset ℝ → Finset A) (k r : ℕ) :=
  (range (k+1)).biUnion fun s =>
    (range (k*k+1)).biUnion fun m =>
      (candidates e k r s m).biUnion fun u =>
        (univ : Finset Bool).biUnion (fixed (P (support e u)))

private lemma forbid_card (e : A → ℝ) (he : Function.Injective e)
    (P : Finset ℝ → Finset A)
    (hP : ∀ U : Finset ℝ, (∀ x ∈ U, ∃ a, e a = x) → (U - U).card ≤ 4 * (P U).card + 1)
    {r k q : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r) (hb : 1024 * r ≤ k)
    (hN : Fintype.card A + 1 ≤ 2 ^ q) (hq : 4096 * q ≤ k) :
    (forbidden e P k r).card * 2 ^ 1 ≤ 2 ^ Fintype.card A := by
  have hk' : 0 < k := by rw [hk]; positivity
  apply union_card _ _ 1 (r+1)
  · rw [card_range, pow_succ, ← hk]; omega
  intro s hs
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  apply union_card _ _ _ (r+r+1)
  · rw [card_range,pow_succ,pow_add,← hk]
    have : 0 < k*k := by positivity
    omega
  intro m _
  let d := 32 * m / k
  apply union_card _ _ _ ((r * 12 + 1) * s + q * d)
  · have hd (u) (hu : u ∈ candidates e k r s m) : finrank ℝ (space (e ∘ u)) ≤ d := by
      apply (Nat.le_div_iff_mul_le hk').mpr
      rw [mul_comm]
      exact (mem_filter.mp hu).2.2.2.2
    refine (count_grid e he _ d hd).trans ?_
    rw [pow_add, pow_mul, pow_mul]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left hN _)
    have h : s ^ 12 ≤ k ^ 12 := Nat.pow_le_pow_left hs' _
    rw [pow_succ 2 (r * 12), pow_mul, ← hk]
    have : 0 < k ^ 12 := by positivity
    omega
  intro u hu
  obtain ⟨hm,hl,heq,_⟩ := (mem_filter.mp hu).2
  have hp := hP (support e u) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,rfl⟩)
  have hbud := budget hr hq hm hl hb
  apply union_card _ _ _ 1
  · simp
  intro b _
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)).trans
    (fixed_card _ b)
  unfold d
  omega

private lemma avoid (e : A → ℝ) (he : Function.Injective e)
    (P : Finset ℝ → Finset A)
    (hP : ∀ U : Finset ℝ, (∀ x ∈ U, ∃ a, e a = x) → (U - U).card ≤ 4 * (P U).card + 1)
    {r k q : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r) (hb : 64 * (128 * (1024 * r)) ^ 2 ≤ k)
    (hN : Fintype.card A + 1 ≤ 2 ^ q) (hq : 4096 * q ≤ k) :
    ∃ W : Finset A, ∀ t : Finset A, ∀ b : Bool,
      (∀ U ⊆ t.image e, ∀ z ∈ P U, (z ∈ W ↔ b = true)) → t.card ≤ k := by
  have h := forbid_card e he P hP hr hk (by nlinarith) hN hq
  have hn : ¬ univ ⊆ forbidden e P k r := by
    intro hs
    have hle := card_le_card hs
    rw [card_univ,Fintype.card_finset] at hle
    have : 0 < 2 ^ Fintype.card A := by positivity
    rw [pow_one] at h
    omega
  obtain ⟨W,_,hw⟩ := not_subset.mp hn
  refine ⟨W,fun t b ht => ?_⟩
  by_contra! hc
  have hti : k ≤ (t.image e).card := by rw [card_image_of_injective _ he]; omega
  obtain ⟨T,hT,heq⟩ := exists_subset_card_eq hti
  obtain ⟨s,hs,m,hm,u,hu,hsu⟩ := witness e hr hk hb T heq (by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_image.mp (hT hx)
    exact ⟨_,ha⟩)
  apply hw
  exact mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨m,mem_range.mpr (by omega),mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr
      ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht _ (hsu.trans hT)⟩⟩⟩⟩⟩

end Witness

section Cyclic

variable {G : Type} [AddCommGroup G] [Fintype G] {N : ℕ} [NeZero N]
  (e : G ≃+ ZMod N)

private def liftVal (x : G) : ℝ := (e x).val

omit [Fintype G] in
private lemma lift_inj : Function.Injective (liftVal e) := by
  intro x y h
  exact e.injective (ZMod.val_injective N (Nat.cast_injective (R := ℝ) h))

private def rep (d : G) := if (e d).val ≤ (e (-d)).val then d else -d

omit [Fintype G] in
private lemma rep_neg (d : G) : rep e (-d) = rep e d := by
  unfold rep
  rw [neg_neg]
  rcases lt_trichotomy (e d).val (e (-d)).val with h|h|h
  · rw [if_neg (not_le.mpr h), if_pos h.le]
  · rw [if_pos h.ge, if_pos h.le]
    exact e.injective (ZMod.val_injective N h.symm)
  · rw [if_pos h.le, if_neg (not_le.mpr h)]

private def bits (U : Finset ℝ) : Finset G := by
  classical
  exact univ.filter fun z => ∃ x y : G, liftVal e x ∈ U ∧ liftVal e y ∈ U ∧
    x ≠ y ∧ rep e (x - y) = z

omit [NeZero N] in
private lemma mem_bits {U : Finset ℝ} {z : G} :
    z ∈ bits e U ↔ ∃ x y : G, liftVal e x ∈ U ∧ liftVal e y ∈ U ∧
      x ≠ y ∧ rep e (x - y) = z := by
  classical
  simp [bits]

omit [Fintype G] in
private lemma lift_sub {x y : G} (h : (e y).val ≤ (e x).val) :
    liftVal e (x-y) = liftVal e x - liftVal e y := by
  unfold liftVal
  rw [map_sub, ZMod.val_sub h, Nat.cast_sub h]

private lemma enough_bits (U : Finset ℝ) (h : ∀ a ∈ U, ∃ x, liftVal e x = a) :
    (U - U).card ≤ 4 * (bits e U).card + 1 := by
  classical
  let B := bits e U
  let F := B.image (liftVal e) ∪ B.image (fun d => liftVal e (-d))
  have hp (x y : G) (hx : liftVal e x ∈ U) (hy : liftVal e y ∈ U)
      (hn : x ≠ y) (hle : (e y).val ≤ (e x).val) :
      liftVal e x - liftVal e y ∈ F := by
    rw [← lift_sub e hle]
    have hr : rep e (x-y) ∈ B := (mem_bits e).mpr ⟨x,y,hx,hy,hn,rfl⟩
    unfold rep at hr
    split at hr
    · exact mem_union_left _ (mem_image_of_mem _ hr)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hr,by simp⟩)
  have hs : U - U ⊆ insert 0 (F ∪ F.image Neg.neg) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,rfl⟩ := h _ ha
    obtain ⟨y,rfl⟩ := h _ hb
    by_cases he : x = y
    · simp [he]
    apply mem_insert_of_mem
    rcases le_total (e y).val (e x).val with hl|hl
    · exact mem_union_left _ (hp x y ha hb he hl)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hp y x hb ha (Ne.symm he) hl,neg_sub ..⟩)
  have hf : F.card ≤ B.card + B.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have hg : (F ∪ F.image Neg.neg).card ≤ F.card + F.card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  change _ ≤ 4 * B.card + 1
  have := (card_le_card hs).trans (card_insert_le ..)
  omega

end Cyclic

private lemma threshold {r : ℕ} (hr : 64 ≤ r) :
    64 * (128 * (1024 * r)) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ 2 r]
    nlinarith [Nat.mul_le_mul_right r hr]

private lemma ceil_pow {q : ℕ} (hq : 1 < q) :
    2 ^ Nat.clog 2 q ≤ 2 * q := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hq
  cases he : Nat.clog 2 q with
  | zero => simp; omega
  | succ n =>
    rw [he, Nat.pred_succ] at h
    rw [pow_succ]
    omega

private lemma log_size {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 (N+1) : ℝ) ≤ 4 * Real.log N := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
    (show 1 < N+1 by omega)
  let q := Nat.clog 2 (N+1)
  have hle : (2 : ℝ) ^ q.pred ≤ N := by
    exact_mod_cast Nat.le_of_lt_succ h
  have ht := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at ht
  have hk := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ N by exact_mod_cast hN)
  have hs : (q : ℝ) ≤ q.pred + (1 : ℝ) := by
    exact_mod_cast (show q ≤ q.pred + 1 by unfold q; rw [Nat.pred_eq_sub_one]; omega)
  have hl : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  change (q : ℝ) ≤ _
  nlinarith [Nat.cast_nonneg (α := ℝ) q.pred]

private lemma parameters {N : ℕ} (hN : 2 ≤ N) :
    ∃ r q : ℕ, 1 ≤ r ∧ 64 * (128 * (1024 * r)) ^ 2 ≤ 2 ^ r ∧
      N + 1 ≤ 2 ^ q ∧ 4096 * q ≤ 2 ^ r ∧
      (2 : ℝ) ^ r ≤ (2 ^ 64 * 8) * Real.log N := by
  let q := Nat.clog 2 (N+1)
  have hn : N+1 ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hq : 1 < q := by
    by_contra! h
    have := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    norm_num at this
    omega
  refine ⟨64 + Nat.clog 2 q,q,by omega,threshold (by omega),hn,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_pow_clog (by decide) q)
  · rw [pow_add, mul_assoc]
    have he : (2 : ℝ) ^ Nat.clog 2 q ≤ 2 * q := by exact_mod_cast ceil_pow hq
    have hl : (q : ℝ) ≤ 4 * Real.log N := log_size hN
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open OMA.S_opg_ramsey_properties_of_cayley_graphs

private lemma transfer {G : Type} [AddCommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (e : G ≃+ ZMod N) (W : Finset G) (k : ℕ)
    (hw : ∀ t : Finset G, ∀ b : Bool,
      (∀ U ⊆ t.image (liftVal e), ∀ z ∈ bits e U, (z ∈ W ↔ b = true)) → t.card ≤ k)
    (t : Finset G) (b : Bool)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      ((cayley {d : G | rep e d ∈ W}).Adj x y ↔ b = true)) : t.card ≤ k := by
  apply hw t b
  intro U hu z hz
  obtain ⟨x,y,hx,hy,hne,rfl⟩ := (mem_bits e).mp hz
  have hm (a : G) (ha : liftVal e a ∈ U) : a ∈ t := by
    obtain ⟨c,hc,he⟩ := mem_image.mp (hu ha)
    exact lift_inj e he ▸ hc
  have h := ht x (hm x hx) y (hm y hy) hne
  rw [cayley, SimpleGraph.fromRel_adj] at h
  change (x ≠ y ∧ (rep e (x-y) ∈ W ∨ rep e (y-x) ∈ W) ↔ b = true) at h
  rw [← neg_sub x y, rep_neg] at h
  simpa [hne] using h

end

end CyclicWitness

open CyclicWitness OMA.S_opg_ramsey_properties_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R2.H1 := by
  classical
  refine ⟨2 ^ 64 * 8, ?_⟩
  intro G _ _ hN hcyc
  have hn : 2 ≤ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  let _ : NeZero (Nat.card G) := ⟨by omega⟩
  let e := (zmodAddCyclicAddEquiv (G := G) ⟨hcyc⟩).symm
  obtain ⟨r,q,hr,hb,hq,hk,hlog⟩ := parameters hN
  obtain ⟨W,hw⟩ := avoid (liftVal e) (lift_inj e) (bits e) (enough_bits e)
    hr rfl hb hq hk
  have bound (t : Finset G) (ht : t.card ≤ 2 ^ r) :
      (t.card : ℝ) ≤ 2 ^ 64 * 8 * Real.log (Fintype.card G) :=
    le_trans (by exact_mod_cast ht) hlog
  refine ⟨{d : G | rep e d ∈ W}, ?_, ?_, ?_⟩
  · intro d hd
    change rep e (-d) ∈ W
    rwa [rep_neg]
  · intro t ht
    rw [SimpleGraph.isClique_iff] at ht
    exact bound t (transfer e W _ hw t true (fun _ hx _ hy hn =>
      iff_of_true (ht hx hy hn) rfl))
  · intro t ht
    rw [SimpleGraph.isIndepSet_iff] at ht
    exact bound t (transfer e W _ hw t false (fun _ hx _ hy hn =>
      iff_of_false (ht hx hy hn) (by decide)))
