import OMAStatements.S_mo_351913
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_351913 Cardinal
universe u

section
variable {I : Type u} [LinearOrder I] [DecidableEq I]

lemma sub_cond {p q : Finset (I × ℕ × I)} (h : p ⊆ q) (hq : q ∈ Cond I) : p ∈ Cond I :=
  ⟨fun x hx => hq.1 x (h hx), fun x hx y hy => hq.2 x (h hx) y (h hy)⟩

lemma insert_cond {p : Finset (I × ℕ × I)} (hp : p ∈ Cond I) {x y : I} {n : ℕ} (hyx : y < x)
    (h : ∀ z, (x, n, z) ∉ p) : insert (x, n, y) p ∈ Cond I := by
  constructor
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hyx
    · exact hp.1 w hw
  · rintro ⟨a, m, b⟩ hw ⟨a', m', b'⟩ hv h1 h2
    simp only at h1 h2
    subst h1 h2
    rcases Finset.mem_insert.1 hw with e | hw1 <;> rcases Finset.mem_insert.1 hv with e' | hv1
    · simp_all
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact absurd hv1 (h _)
    · simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      exact absurd hw1 (h _)
    · exact hp.2 _ hw1 _ hv1 rfl rfl

lemma part1 [WellFoundedLT I] [NoMaxOrder I] [Nonempty I]
    (H : ∀ a : I, ∀ f : (Stage a) × ℕ → I, ∃ u, ∀ x, f x ≤ u)
    (Hω : ∀ f : ℕ → I, ∃ u, ∀ n, f n ≤ u)
    (r : ℕ → Bool → Set (Finset (I × ℕ × I))) (hr : IsRealName (Cond I) r) :
    ∃ (a : I) (s : _), IsRealName (Stage a) s ∧ ForcedEq r s := by
  have step : ∀ a : I, ∃ u, a ≤ u ∧ ∀ p ∈ Stage a, ∀ n, ∃ q ∈ Stage u, p ⊆ q ∧ ∃ b, q ∈ r n b := by
    intro a
    have h1 : ∀ x : (Stage a) × ℕ, ∃ v : I, ∃ q ∈ Stage v, x.1.1 ⊆ q ∧ ∃ b, q ∈ r x.2 b := by
      rintro ⟨⟨p, hp⟩, n⟩
      obtain ⟨q, hpq, b, hq⟩ := hr.dense n p hp.1
      obtain ⟨M, hM⟩ := (q.image (fun x => x.1)).exists_le
      obtain ⟨v, hv⟩ := exists_gt M
      exact ⟨v, q, ⟨hr.sub _ _ hq, fun x hx =>
        (hM _ (Finset.mem_image_of_mem _ hx)).trans_lt hv⟩, hpq, b, hq⟩
    choose f hf using h1
    obtain ⟨u, hu⟩ := H a f
    refine ⟨max a u, le_max_left _ _, fun p hp n => ?_⟩
    obtain ⟨q, hq, h2, h3⟩ := hf (⟨p, hp⟩, n)
    exact ⟨q, ⟨hq.1, fun x hx => (hq.2 x hx).trans_le ((hu _).trans (le_max_right _ _))⟩, h2, h3⟩
  choose g hg1 hg2 using step
  let A : ℕ → I := fun n => g^[n] (Classical.arbitrary I)
  have hA : ∀ n, A (n+1) = g (A n) := fun n => Function.iterate_succ_apply' _ _ _
  have hAm : Monotone A := monotone_nat_of_le_succ (fun n => by rw [hA]; exact hg1 _)
  obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {u | ∀ n, A n ≤ u} (Hω A)
  have hlt : ∀ x, x < a → ∃ n, x < A n := by
    intro x hx
    by_contra h
    push Not at h
    exact hmin x h hx
  have hfin : ∀ p : Finset (I × ℕ × I), (∀ x ∈ p, x.1 < a) → ∃ N, ∀ x ∈ p, x.1 < A N := by
    intro p
    induction p using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert x p _ ih =>
      intro h
      obtain ⟨N, hN⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      obtain ⟨M, hM⟩ := hlt x.1 (h x (Finset.mem_insert_self _ _))
      refine ⟨max N M, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hM.trans_le (hAm (le_max_right _ _))
      · exact (hN y hy).trans_le (hAm (le_max_left _ _))
  refine ⟨a, fun n b => r n b ∩ Stage a, ⟨fun n b => Set.inter_subset_right, ?_, ?_, ?_⟩, ?_⟩
  · exact fun n b p hp q hq hpq => ⟨hr.mono n b p hp.1 q hq.1 hpq, hq⟩
  · intro n p hp
    obtain ⟨N, hN⟩ := hfin p hp.2
    obtain ⟨q, hq, hpq, b, hb⟩ := hg2 (A N) p ⟨hp.1, hN⟩ n
    rw [← hA] at hq
    exact ⟨q, hpq, b, hb, hq.1, fun x hx => (hq.2 x hx).trans_le (ha _)⟩
  · exact fun n b b' p hp q hq h => hr.coherent n b b' p hp.1 q hq.1 h
  · exact fun n b b' p hp q hq h => hr.coherent n b b' p hp q hq.1 h

lemma part2 [NoMaxOrder I] (c : I) (e : I → I) (z₀ z₁ : I) (h01 : z₀ < z₁) (hc : ∃ i, i < c)
    (he : ∀ i, z₁ < e i) (hcof : ∀ a, ∃ i < c, a ≤ e i) :
    ∃ r, IsRealName (Cond I) r ∧ ∀ (a : I) (s : _), IsRealName (Stage a) s → ForcedNe r s := by
  refine ⟨fun n b => {p | p ∈ Cond I ∧ ∃ i x, (c, n, i) ∈ p ∧ (e i, n, x) ∈ p ∧ b = decide (x = z₀)},
    ⟨fun n b p hp => hp.1, ?_, ?_, ?_⟩, ?_⟩
  · rintro n b p ⟨_, i, x, h1, h2, h3⟩ q hq hpq
    exact ⟨hq, i, x, hpq h1, hpq h2, h3⟩
  · intro n p hp
    have s1 : ∃ q ∈ Cond I, p ⊆ q ∧ ∃ i, (c, n, i) ∈ q := by
      by_cases h : ∃ i, (c, n, i) ∈ p
      · exact ⟨p, hp, subset_rfl, h⟩
      · push Not at h
        obtain ⟨i, hi⟩ := hc
        exact ⟨_, insert_cond hp hi h, Finset.subset_insert _ _, i, Finset.mem_insert_self _ _⟩
    obtain ⟨q, hq, hpq, i, hi⟩ := s1
    by_cases h : ∃ x, (e i, n, x) ∈ q
    · obtain ⟨x, hx⟩ := h
      exact ⟨q, hpq, _, hq, i, x, hi, hx, rfl⟩
    · push Not at h
      exact ⟨_, hpq.trans (Finset.subset_insert _ _), _, insert_cond hq (h01.trans (he i)) h, i, z₀,
        Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _, rfl⟩
  · rintro n b b' p ⟨_, i, x, h1, h2, h3⟩ q ⟨_, i', x', h1', h2', h3'⟩ h
    have e1 : i = i' := h.2 _ (Finset.mem_union_left _ h1) _ (Finset.mem_union_right _ h1') rfl rfl
    subst e1
    have e2 : x = x' := h.2 _ (Finset.mem_union_left _ h2) _ (Finset.mem_union_right _ h2') rfl rfl
    subst e2
    rw [h3, h3']
  · intro a s hs p hp
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (p.image (fun x => x.2.1))
    have hn' : ∀ x y, (x, n, y) ∉ p := fun x y h => hn (Finset.mem_image_of_mem _ h)
    obtain ⟨d, hd⟩ := exists_gt (max a c)
    obtain ⟨i, hic, hi⟩ := hcof d
    have hai : a < e i := ((le_max_left _ _).trans_lt hd).trans_le hi
    have hci : c < e i := ((le_max_right _ _).trans_lt hd).trans_le hi
    have hp1 := insert_cond hp hic (hn' c)
    set p1 := insert (c, n, i) p with hp1d
    obtain ⟨t, hpt, b, ht⟩ := hs.dense n (p1.filter (fun x => x.1 < a))
      ⟨sub_cond (Finset.filter_subset _ _) hp1, fun x hx => (Finset.mem_filter.1 hx).2⟩
    have htS := hs.sub _ _ ht
    have hu : p1 ∪ t ∈ Cond I := by
      have key : ∀ x ∈ p1, ∀ y ∈ t, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 = y.2.2 := by
        intro x hx y hy h1 h2
        exact htS.1.2 x (hpt (Finset.mem_filter.2 ⟨hx, h1 ▸ htS.2 y hy⟩)) y hy h1 h2
      constructor
      · intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hp1.1 x hx
        · exact htS.1.1 x hx
      · intro x hx y hy h1 h2
        rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
        · exact hp1.2 x hx y hy h1 h2
        · exact key x hx y hy h1 h2
        · exact (key y hy x hx h1.symm h2.symm).symm
        · exact htS.1.2 x hx y hy h1 h2
    have hfree : ∀ z, (e i, n, z) ∉ p1 ∪ t := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · rcases Finset.mem_insert.1 hz with hz | hz
        · exact hci.ne' (congrArg Prod.fst hz)
        · exact hn' _ _ hz
      · exact (htS.2 _ hz).not_gt hai
    obtain ⟨x, hx, hxb⟩ : ∃ x, x < e i ∧ (!b) = decide (x = z₀) := by
      cases b
      · exact ⟨z₀, h01.trans (he i), by simp⟩
      · exact ⟨z₁, he i, by simp [h01.ne']⟩
    refine ⟨_, insert_cond hu hx hfree, ?_, n, !b, ⟨insert_cond hu hx hfree, i, x, ?_, ?_, hxb⟩,
      t, by simpa using ht, ?_⟩
    · intro y hy
      simp [hp1d, hy]
    · simp [hp1d]
    · simp
    · intro y hy
      simp [hy]
end

lemma bdd {I : Type u} [LinearOrder I] [NoMaxOrder I] {β : Type u} (h : #β < Order.cof I) (f : β → I) :
    ∃ u, ∀ x, f x ≤ u := by
  by_contra hc
  push Not at hc
  have : IsCofinal (Set.range f) := fun a => by
    obtain ⟨x, hx⟩ := hc a
    exact ⟨_, ⟨x, rfl⟩, hx.le⟩
  exact ((Order.cof_le this).trans mk_range_le).not_gt h

end OMA_Helpers

open OMA_Helpers OMA.S_mo_351913 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_351913.main := by
  intro k hk _
  haveI : NoMaxOrder k.ord.ToType := Cardinal.noMaxOrder hk.le
  have hcard : #k.ord.ToType = k := Cardinal.mk_ord_toType k
  haveI : Infinite k.ord.ToType := Cardinal.infinite_iff.2 (by rw [hcard]; exact hk.le)
  constructor
  · intro hreg r hr
    have hcof : Order.cof k.ord.ToType = k := by rw [Ordinal.cof_toType, hreg.cof_ord]
    refine part1 (fun a f => bdd ?_ f) (fun f => ?_) r hr
    · rw [hcof]
      have hIio : #(Set.Iio a) < k := by
        have := Cardinal.mk_Iio_lt a (by simp)
        rwa [hcard] at this
      let F : (Stage a) × ℕ → Finset (Set.Iio a × ℕ × Set.Iio a) × ℕ := fun x =>
        (x.1.1.attach.image (fun y => (⟨y.1.1, x.1.2.2 _ y.2⟩, y.1.2.1,
          ⟨y.1.2.2, (x.1.2.1.1 _ y.2).trans (x.1.2.2 _ y.2)⟩)), x.2)
      have hF : Function.Injective F := by
        rintro ⟨⟨p, hp⟩, n⟩ ⟨⟨q, hq⟩, m⟩ h
        have h1 := congrArg Prod.fst h
        have h2 : n = m := congrArg Prod.snd h
        have h3 := congrArg (Finset.image (fun y : Set.Iio a × ℕ × Set.Iio a =>
          ((y.1.1, y.2.1, y.2.2.1) : k.ord.ToType × ℕ × k.ord.ToType))) h1
        simp only [F, Finset.image_image] at h3
        have h4 : ∀ p : Finset (k.ord.ToType × ℕ × k.ord.ToType),
          p.attach.image (fun y => y.1) = p := fun p => Finset.attach_image_val
        have h5 : p = q := (h4 p).symm.trans (h3.trans (h4 q))
        subst h5 h2
        rfl
      refine (Cardinal.mk_le_of_injective hF).trans_lt ?_
      have h1 : #(Finset (Set.Iio a × ℕ × Set.Iio a)) < k := by
        have h0 : #(Set.Iio a × ℕ × Set.Iio a) < k := by
          simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
          exact Cardinal.mul_lt_of_lt hk.le hIio (Cardinal.mul_lt_of_lt hk.le hk hIio)
        rcases finite_or_infinite (Set.Iio a × ℕ × Set.Iio a) with h | h
        · exact (Cardinal.lt_aleph0_of_finite _).trans hk
        · rwa [Cardinal.mk_finset_of_infinite]
      simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.mul_lt_of_lt hk.le h1 hk
    · obtain ⟨u, hu⟩ := bdd (β := ULift ℕ) (by rw [hcof]; simpa using hk) (fun n => f n.down)
      exact ⟨u, fun n => hu ⟨n⟩⟩
  · intro hreg
    have hcof : Order.cof k.ord.ToType < k := by
      rw [Ordinal.cof_toType]
      by_contra h
      exact hreg ⟨hk.le, not_lt.1 h⟩
    obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq k.ord.ToType
    obtain ⟨c, hc⟩ := Ordinal.typein_surj (α := k.ord.ToType) (· < ·)
      (o := (Order.cof k.ord.ToType).ord) (by
        rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.2 hcof)
    have hc' : #S ≤ #(Set.Iio c) := by
      rw [hSc]
      have := congrArg Ordinal.card hc
      rw [Cardinal.card_ord] at this
      exact this.symm.le
    obtain ⟨j⟩ := hc'
    haveI hSn : Nonempty S := hS.nonempty.to_subtype
    let z₀ : k.ord.ToType := Classical.arbitrary _
    obtain ⟨z₁, h01⟩ := exists_gt z₀
    obtain ⟨z₂, h12⟩ := exists_gt z₁
    classical
    let e : k.ord.ToType → k.ord.ToType := fun i =>
      if h : i < c then max z₂ (Function.invFun j ⟨i, h⟩ : S).1 else z₂
    refine part2 c e z₀ z₁ h01 ⟨_, (j (Classical.arbitrary S)).2⟩ (fun i => ?_) (fun a => ?_)
    · dsimp only [e]
      split_ifs
      · exact h12.trans_le (le_max_left _ _)
      · exact h12
    · obtain ⟨b, hb, hab⟩ := hS a
      refine ⟨_, (j ⟨b, hb⟩).2, ?_⟩
      have h1 : (j ⟨b, hb⟩).1 < c := (j ⟨b, hb⟩).2
      dsimp only [e]
      rw [dif_pos h1, Function.leftInverse_invFun j.injective]
      exact hab.trans (le_max_right _ _)
