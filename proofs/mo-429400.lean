import OMAStatements.S_mo_429400
import Mathlib

open Cardinal ZFSet OMA.S_mo_429400

universe u

namespace OMA_Helpers

inductive Tm : Type
  | par (i : ℕ) | ind (i : ℕ) | nil | app (a b : Tm) | fn (a : Tm)
  deriving Encodable

noncomputable def ev {K : Type u} [LinearOrder K] (F : List ZFSet.{u} → ZFSet.{u}) (e : K → ZFSet.{u}) :
    Tm → List ZFSet.{u} → Finset K → List ZFSet.{u}
  | .par i, l, _ => l[i]?.toList
  | .ind i, _, s => ((s.sort (· ≤ ·))[i]?.map e).toList
  | .nil, _, _ => []
  | .app a b, l, s => ev F e a l s ++ ev F e b l s
  | .fn a, l, s => [F (ev F e a l s)]

theorem ev_mono {K : Type u} [LinearOrder K] (F : List ZFSet.{u} → ZFSet.{u}) (e : K → ZFSet.{u})
    {l l' : List ZFSet.{u}} {s s' : Finset K} (hl : l ⊆ l') (hs : s ⊆ s') (t : Tm) :
    ∃ t', ev F e t' l' s' = ev F e t l s := by
  induction t with
  | par i =>
    rcases h : l[i]? with _ | x
    · exact ⟨.nil, by simp [ev, h]⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hl (List.mem_of_getElem? h))
      exact ⟨.par j, by simp [ev, h, hj]⟩
  | ind i =>
    rcases h : (s.sort (· ≤ ·))[i]? with _ | x
    · exact ⟨.nil, by simp [ev, h]⟩
    · have h1 : x ∈ s'.sort (· ≤ ·) := by
        have := List.mem_of_getElem? h
        simp at this ⊢
        exact hs this
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
      exact ⟨.ind j, by simp [ev, h, hj]⟩
  | nil => exact ⟨.nil, rfl⟩
  | app a b iha ihb =>
    obtain ⟨a', ha⟩ := iha
    obtain ⟨b', hb⟩ := ihb
    exact ⟨.app a' b', by simp [ev, ha, hb]⟩
  | fn a iha =>
    obtain ⟨a', ha⟩ := iha
    exact ⟨.fn a', by simp [ev, ha]⟩

theorem ev_list {K : Type u} [LinearOrder K] (F : List ZFSet.{u} → ZFSet.{u}) (e : K → ZFSet.{u})
    (Y : ZFSet.{u}) (H : Set K) (l : List ZFSet.{u})
    (h : ∀ x ∈ l, ∃ t l0, ∃ s : Finset K, (∀ z ∈ l0, z ∈ Y) ∧ ↑s ⊆ H ∧ ev F e t l0 s = [x]) :
    ∃ t l0, ∃ s : Finset K, (∀ z ∈ l0, z ∈ Y) ∧ ↑s ⊆ H ∧ ev F e t l0 s = l := by
  induction l with
  | nil => exact ⟨.nil, [], ∅, by simp, by simp, rfl⟩
  | cons x l ih =>
    obtain ⟨t1, l1, s1, h1, h1', h1''⟩ := h x (by simp)
    obtain ⟨t2, l2, s2, h2, h2', h2''⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨t1', e1⟩ := ev_mono F e (List.subset_append_left l1 l2)
      (Finset.subset_union_left (s₁ := s1) (s₂ := s2)) t1
    obtain ⟨t2', e2⟩ := ev_mono F e (List.subset_append_right l1 l2)
      (Finset.subset_union_right (s₁ := s1) (s₂ := s2)) t2
    refine ⟨.app t1' t2', l1 ++ l2, s1 ∪ s2, ?_, by simp [h1', h2'], by simp [ev, e1, e2, h1'', h2'']⟩
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    exacts [h1 z hz, h2 z hz]

theorem split_unique {K : Type u} [LinearOrder K] {s t s' t' : Finset K} (hst : s.card = t.card)
    (hst' : s'.card = t'.card) (h : ∀ x ∈ s, ∀ y ∈ t, x < y) (h' : ∀ x ∈ s', ∀ y ∈ t', x < y)
    (hu : s' ∪ t' = s ∪ t) : s' = s ∧ t' = t := by
  have d : Disjoint s t := Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h x hx x hy)
  have d' : Disjoint s' t' := Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h' x hx x hy)
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint d'] at hc
  have hm : ∀ x, x ∈ s' ∨ x ∈ t' ↔ x ∈ s ∨ x ∈ t := fun x => by
    rw [← Finset.mem_union, hu, Finset.mem_union]
  have hs : s' = s := by
    by_cases h1 : s' ⊆ s
    · exact Finset.eq_of_subset_of_card_le h1 (by omega)
    · obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h1
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)).symm
      by_contra hx'
      have a1 := h' y hy x (((hm x).2 (.inl hx)).resolve_left hx')
      have a2 := h x hx y (((hm y).1 (.inl hy)).resolve_left hy')
      exact lt_asymm a1 a2
  subst hs
  refine ⟨rfl, ?_⟩
  ext x
  have := hm x
  have a1 : x ∈ s' → x ∉ t := fun h => Finset.disjoint_left.1 d h
  have a2 : x ∈ s' → x ∉ t' := fun h => Finset.disjoint_left.1 d' h
  tauto

theorem above {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {H : Set κ.ord.ToType} (hH : #H = κ)
    {B : Set κ.ord.ToType} (hB : #B < κ) (n : ℕ) :
    ∃ v : Finset κ.ord.ToType, ↑v ⊆ H ∧ v.card = n ∧ ∀ b ∈ B, ∀ x ∈ v, b < x := by
  have h1 : ∃ m, ∀ b ∈ B, b ≤ m := by
    by_contra! hc
    have : IsCofinal B := fun m => by
      obtain ⟨b, hb, hb'⟩ := hc m
      exact ⟨b, hb, hb'.le⟩
    have h2 := Order.cof_le this
    have h3 := hκ.le_cof_ord
    rw [← Ordinal.cof_toType] at h3
    exact absurd (h3.trans h2) (not_le.2 hB)
  obtain ⟨m, hm⟩ := h1
  have h4 : #(Set.Iic m) < κ := by
    have := mk_Iic_lt m (by simp) (by simpa using hκ.aleph0_lt.le)
    simpa using this
  have h5 : (H \ Set.Iic m).Infinite := by
    intro hf
    have h6 : #H ≤ #(↑(H \ Set.Iic m)) + #(Set.Iic m) := by
      refine (mk_le_mk_of_subset ?_).trans (mk_union_le _ _)
      intro x hx
      by_cases x ∈ Set.Iic m <;> simp_all
    rw [hH] at h6
    exact absurd h6 (not_le.2 (add_lt_of_lt hκ.aleph0_lt.le ((lt_aleph0_iff_set_finite.2 hf).trans hκ.aleph0_lt) h4))
  obtain ⟨v, hv, hv'⟩ := h5.exists_subset_card_eq n
  refine ⟨v, fun x hx => (hv hx).1, hv', fun b hb x hx => ?_⟩
  exact (hm b hb).trans_lt (not_le.1 (hv hx).2)

theorem ramsey_colors {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hR : Ramsey κ) {C : Type u}
    (hC : #C < κ) (g : Finset κ.ord.ToType → C) : ∃ H : Set κ.ord.ToType, #H = κ ∧
    ∀ s t : Finset κ.ord.ToType, ↑s ⊆ H → ↑t ⊆ H → s.card = t.card → g s = g t := by
  classical
  obtain ⟨H, hH, hh⟩ := hR fun v => decide (∃ s t : Finset κ.ord.ToType, s.card = t.card ∧
    (∀ x ∈ s, ∀ y ∈ t, x < y) ∧ s ∪ t = v ∧ g s = g t)
  have key : ∀ s v : Finset κ.ord.ToType, ↑s ⊆ H → ↑v ⊆ H → s.card = v.card →
      (∀ x ∈ s, ∀ y ∈ v, x < y) → g s = g v := by
    intro s v hs hv hc hlt
    let S : C → Set κ.ord.ToType := fun c =>
      if h : ∃ r : Finset κ.ord.ToType, ↑r ⊆ H ∧ r.card = s.card ∧ g r = c then ↑h.choose else ∅
    have hS : #(⋃ c, S c) < κ := by
      refine (card_iUnion_lt_iff_forall_of_isRegular hκ.isRegular hC).2 fun c => ?_
      refine lt_of_lt_of_le (lt_aleph0_iff_set_finite.2 ?_) hκ.aleph0_lt.le
      by_cases h : ∃ r : Finset κ.ord.ToType, ↑r ⊆ H ∧ r.card = s.card ∧ g r = c
      · simp only [S, dif_pos h]; exact Finset.finite_toSet _
      · simp only [S, dif_neg h]; exact Set.finite_empty
    obtain ⟨w, hw, hwc, hwB⟩ := above hκ hH hS s.card
    have h : ∃ r : Finset κ.ord.ToType, ↑r ⊆ H ∧ r.card = s.card ∧ g r = g w := ⟨w, hw, hwc, rfl⟩
    have h1 := h.choose_spec
    have h2 : S (g w) = ↑h.choose := by simp only [S, dif_pos h]
    set r := h.choose
    have h3 : ∀ x ∈ r, ∀ y ∈ w, x < y := fun x hx y hy =>
      hwB x (Set.mem_iUnion.2 ⟨g w, by rw [h2]; exact hx⟩) y hy
    have h4 := hh (r ∪ w) (s ∪ v) (by simp [h1.1, hw]) (by simp [hs, hv]) (by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · omega
      · exact Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (hlt x hx x hy)
      · exact Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h3 x hx x hy))
    have h5 : ∃ s' t' : Finset κ.ord.ToType, s'.card = t'.card ∧
      (∀ x ∈ s', ∀ y ∈ t', x < y) ∧ s' ∪ t' = s ∪ v ∧ g s' = g t' :=
      (decide_eq_decide.1 h4).1 ⟨r, w, by omega, h3, rfl, h1.2.2⟩
    obtain ⟨s', t', a1, a2, a3, a4⟩ := h5
    obtain ⟨rfl, rfl⟩ := split_unique hc a1 hlt a2 a3
    exact a4
  refine ⟨H, hH, fun s t hs ht hc => ?_⟩
  obtain ⟨w, hw, hwc, hwB⟩ := above hκ hH (B := ↑(s ∪ t))
    ((lt_aleph0_iff_set_finite.2 (Finset.finite_toSet _)).trans hκ.aleph0_lt) s.card
  rw [key s w hs hw hwc.symm fun x hx => hwB x (by simp [hx]),
    key t w ht hw (by omega) fun x hx => hwB x (by simp [hx])]

noncomputable def en (κ : Cardinal.{u}) (k : κ.ord.ToType) : ZFSet.{u} :=
  (k.toOrd : Ordinal).toZFSet

theorem en_inj (κ : Cardinal.{u}) : Function.Injective (en κ) := fun a b h => by
  have := Ordinal.toZFSet_injective h
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext this)

theorem en_mem (κ : Cardinal.{u}) (k : κ.ord.ToType) : en κ k ∈ κ.ord.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 k.toOrd.2

theorem en_surj (κ : Cardinal.{u}) {x : ZFSet.{u}} (hx : x ∈ κ.ord.toZFSet) : ∃ k, en κ k = x := by
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
  exact ⟨Ordinal.ToType.mk ⟨a, ha⟩, by simp [en]⟩

theorem card_colors {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {A : Type u} (hA : #A < κ) :
    #(Tm × List A → Option A) < κ := by
  have h0 : ℵ₀ ≤ max ℵ₀ #A := le_max_left _ _
  have h1 : #(Option A) ≤ max ℵ₀ #A := by
    rw [mk_option]
    exact add_le_of_le h0 (le_max_right _ _) (one_le_aleph0.trans h0)
  have h2 : #(Tm × List A) ≤ max ℵ₀ #A := by
    rw [mk_prod]
    refine mul_le_of_le h0 ?_ ?_
    · exact (lift_le_aleph0.2 (mk_le_aleph0 (α := Tm))).trans h0
    · simpa using mk_list_le_max A
  calc #(Tm × List A → Option A) = #(Option A) ^ #(Tm × List A) := by simp
    _ ≤ (max ℵ₀ #A) ^ (max ℵ₀ #A) :=
      (power_le_power_right h1).trans (power_le_power_left (aleph0_pos.trans_le h0).ne' h2)
    _ = 2 ^ (max ℵ₀ #A) := power_self_eq h0
    _ < κ := hκ.isStrongPrelimit (max_lt hκ.aleph0_lt hA)

theorem indisc {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hR : Ramsey κ)
    (F : List ZFSet.{u} → ZFSet.{u}) (U : ZFSet.{u}) (hU : U.card < κ) :
    ∃ H : Set κ.ord.ToType, #H = κ ∧ ∀ (t : Tm) (l : List ZFSet.{u}) (s s' : Finset κ.ord.ToType)
      (y : ZFSet.{u}), (∀ x ∈ l, x ∈ U) → ↑s ⊆ H → ↑s' ⊆ H → s.card = s'.card → y ∈ U →
      ev F (en κ) t l s = [y] → ev F (en κ) t l s' = [y] := by
  classical
  let v : Shrink.{u} U → ZFSet.{u} := fun x => ((equivShrink U).symm x).1
  have hv : ∀ x ∈ U, ∃ a, v a = x := fun x hx => ⟨equivShrink U ⟨x, hx⟩, by simp [v]⟩
  obtain ⟨H, hH, hh⟩ := ramsey_colors hκ hR (card_colors hκ hU) (fun s p =>
    if h : ∃ x, ev F (en κ) p.1 (p.2.map v) s = [v x] then some h.choose else none)
  refine ⟨H, hH, fun t l s s' y hl hs hs' hc hy he => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l0 : List (Shrink.{u} U), l0.map v = l := by
    clear he
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons x l ih =>
      obtain ⟨l0, rfl⟩ := ih fun z hz => hl z (by simp [hz])
      obtain ⟨a, rfl⟩ := hv x (hl x (by simp))
      exact ⟨a :: l0, rfl⟩
  obtain ⟨a, rfl⟩ := hv y hy
  have h1 := congrFun (hh s s' hs hs' hc) (t, l)
  have h2 : ∃ x, ev F (en κ) t (l.map v) s = [v x] := ⟨a, he⟩
  by_cases h3 : ∃ x, ev F (en κ) t (l.map v) s' = [v x]
  · simp only [dif_pos h2, dif_pos h3, Option.some.injEq] at h1
    have h4 := he.symm.trans h2.choose_spec
    rw [h1] at h4
    rw [h4]
    exact h3.choose_spec
  · simp only [dif_pos h2, dif_neg h3] at h1
    cases h1

theorem part1 {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hR : Ramsey κ) :
    CompletelyJonsson κ := by
  classical
  intro a ha ⟨u0, hu0⟩ hst F hF
  set U := ZFSet.sUnion a with hUdef
  have hrU : rank U < κ.ord := (rank_sUnion_le a).trans_lt (mem_vonNeumann.1 ha)
  have hUV : U ⊆ V_ κ.ord := subset_vonNeumann.2 hrU.le
  have hUc : U.card < κ := by
    refine (card_mono (subset_vonNeumann_self U)).trans_lt ?_
    rw [card_vonNeumann, ← hκ.preBeth_ord]
    exact preBeth_strictMono hrU
  obtain ⟨H, hH, hh⟩ := indisc hκ hR F U hUc
  let P : List ZFSet.{u} → ZFSet.{u} → Prop := fun l y => ∃ (t : Tm) (s : Finset κ.ord.ToType) (m : ℕ),
    l.length = Nat.pair (Nat.pair (Encodable.encode t) s.card) m ∧ ↑s ⊆ H ∧
      ev F (en κ) t (l.take m) s = [y] ∧ y ∈ U
  have hP : ∀ l y y', (∀ x ∈ l, x ∈ U) → P l y → P l y' → y = y' := by
    rintro l y y' hl ⟨t, s, m, h1, h2, h3, h4⟩ ⟨t', s', m', h1', h2', h3', h4'⟩
    rw [h1, Nat.pair_eq_pair, Nat.pair_eq_pair] at h1'
    obtain ⟨⟨e1, e2⟩, rfl⟩ := h1'
    obtain rfl := Encodable.encode_injective e1
    have := hh t (l.take m) s s' y (fun x hx => hl x (List.mem_of_mem_take hx)) h2 h2' e2 h4 h3
    rw [this] at h3'
    simpa using h3'
  obtain ⟨Y, hYa, hYU, hY⟩ := hst (fun l => if h : ∃ y, P l y then h.choose else u0) (by
    intro l _
    by_cases h : ∃ y, P l y
    · obtain ⟨t, s, m, -, -, -, h4⟩ := h.choose_spec
      simp only [dif_pos h]; exact h4
    · simp only [dif_neg h]; exact hu0)
  have hY' : ∀ l y, (∀ x ∈ l, x ∈ Y) → P l y → y ∈ Y := by
    intro l y hl hp
    have h1 := hY l hl
    have h : ∃ y, P l y := ⟨y, hp⟩
    simp only [dif_pos h] at h1
    rwa [hP l y _ (fun x hx => hYU (hl x hx)) hp h.choose_spec]
  obtain ⟨w, hw⟩ : ∃ w, w ∈ Y := ⟨_, hY [] (by simp)⟩
  let X := ZFSet.sep (fun x => ∃ t l0, ∃ s : Finset κ.ord.ToType, (∀ z ∈ l0, z ∈ Y) ∧ ↑s ⊆ H ∧
    ev F (en κ) t l0 s = [x]) (V_ κ.ord)
  have hXU : X ∩ U = Y := by
    ext x
    rw [ZFSet.mem_inter, ZFSet.mem_sep]
    constructor
    · rintro ⟨⟨-, t, l, s, h1, h2, h3⟩, hx⟩
      set N := Nat.pair (Nat.pair (Encodable.encode t) s.card) l.length with hN
      have hle : l.length ≤ N := Nat.right_le_pair _ _
      refine hY' (l ++ List.replicate (N - l.length) w) x ?_ ⟨t, s, l.length, ?_, h2, ?_, hx⟩
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact h1 z hz
        · rw [List.eq_of_mem_replicate hz]; exact hw
      · simp only [List.length_append, List.length_replicate]; omega
      · simpa using h3
    · intro hx
      exact ⟨⟨hUV (hYU hx), .par 0, [x], ∅, by simpa using hx, by simp, by simp [ev]⟩, hYU hx⟩
  refine ⟨X, ⟨?_, ?_⟩, fun x hx => (ZFSet.mem_sep.1 hx).1, fun l hl => ?_⟩
  · rw [hXU]; exact hYa
  · apply le_antisymm
    · refine (card_mono (y := κ.ord.toZFSet) fun x hx => (ZFSet.mem_inter.1 hx).2).trans ?_
      simp
    · refine hH.symm.le.trans ?_
      have hm : ∀ h : H, en κ h ∈ X ∩ κ.ord.toZFSet := fun h => by
        refine ZFSet.mem_inter.2 ⟨ZFSet.mem_sep.2 ⟨κ.ord.toZFSet_subset_vonNeumann (en_mem κ h),
          .ind 0, [], {h.1}, by simp, by simp, by simp [ev]⟩, en_mem κ h⟩
      refine mk_le_of_injective (f := fun h : H => equivShrink _ ⟨en κ h, hm h⟩) fun x y hxy => ?_
      have := (equivShrink _).injective hxy
      exact Subtype.ext (en_inj κ (congrArg Subtype.val this))
  · obtain ⟨t, l0, s, h1, h2, h3⟩ := ev_list F (en κ) Y H l fun x hx => (ZFSet.mem_sep.1 (hl x hx)).2
    exact ZFSet.mem_sep.2 ⟨hF l fun x hx => (ZFSet.mem_sep.1 (hl x hx)).1,
      .fn t, l0, s, h1, h2, by simp [ev, h3]⟩

theorem part2 {κ : Cardinal.{u}} (hκ : ℵ₁ < κ) (hC : CompletelyJonsson κ) : Jonsson κ := by
  classical
  intro f
  let W : ZFSet.{u} := (ord ℵ₁).toZFSet
  have hWc : W.card = ℵ₁ := by simp [W]
  let a := ZFSet.sep (fun x => x.card ≤ ℵ₀) (powerset W)
  have hlim : Order.IsSuccLimit κ.ord := isSuccLimit_ord ((aleph0_le_aleph 1).trans hκ.le)
  have hWκ : ord ℵ₁ < κ.ord := ord_lt_ord.2 hκ
  have ha : a ∈ V_ κ.ord := by
    refine mem_vonNeumann_of_subset (y := powerset W) (fun x hx => (ZFSet.mem_sep.1 hx).1) ?_
    rw [mem_vonNeumann, ZFSet.rank_powerset, Ordinal.rank_toZFSet]
    exact hlim.succ_lt hWκ
  have hU : ZFSet.sUnion a = W := by
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 hy).1 hz
    · intro hz
      refine ⟨{z}, ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun x hx => ?_, ?_⟩, by simp⟩
      · rwa [ZFSet.mem_singleton.1 hx]
      · rw [card_singleton]; exact one_le_aleph0
  have hst : Stat (ZFSet.sUnion a) {X | X ∈ a} := by
    rw [hU]
    intro F hF
    let e : PEmpty.{u+1} → ZFSet.{u} := fun x => x.elim
    let X := ZFSet.sep (fun x => ∃ t l0, ∃ s : Finset PEmpty.{u+1}, (∀ z ∈ l0, z ∈ (∅ : ZFSet.{u})) ∧
      ↑s ⊆ (∅ : Set PEmpty.{u+1}) ∧ ev F e t l0 s = [x]) W
    have hXW : X ⊆ W := fun x hx => (ZFSet.mem_sep.1 hx).1
    refine ⟨X, ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 hXW, ?_⟩, hXW, fun l hl => ?_⟩
    · have hx : ∀ x : X, ∃ t, ev F e t [] ∅ = [x.1] := by
        rintro ⟨x, hx⟩
        obtain ⟨-, t, l0, s, h1, h2, h3⟩ := ZFSet.mem_sep.1 hx
        have : l0 = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => ZFSet.notMem_empty z (h1 z hz)
        subst this
        have : s = ∅ := Finset.eq_empty_of_isEmpty s
        subst this
        exact ⟨t, h3⟩
      choose t ht using hx
      have hinj : Function.Injective t := fun x y hxy => by
        have h1 := ht x
        rw [hxy, ht y] at h1
        exact Subtype.ext (by simpa using h1.symm)
      have : Countable X := hinj.countable
      have : Countable (Shrink.{u} X) := (equivShrink X).symm.injective.countable
      exact mk_le_aleph0
    · obtain ⟨t, l0, s, h1, h2, h3⟩ := ev_list F e ∅ ∅ l fun x hx => (ZFSet.mem_sep.1 (hl x hx)).2
      exact ZFSet.mem_sep.2 ⟨hF l fun x hx => hXW (hl x hx), .fn t, l0, s, h1, h2, by simp [ev, h3]⟩
  have hne : (ZFSet.sUnion a).Nonempty := by
    rw [hU]
    refine ⟨(0 : Ordinal).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 ?_⟩
    rw [ord_pos]
    exact aleph_pos 1
  let F : List ZFSet.{u} → ZFSet.{u} := fun l =>
    if h : ∃ l0 : List κ.ord.ToType, l0.map (en κ) = l then en κ (f h.choose) else en κ (f [])
  have hFe : ∀ l0 : List κ.ord.ToType, F (l0.map (en κ)) = en κ (f l0) := fun l0 => by
    have h : ∃ l1 : List κ.ord.ToType, l1.map (en κ) = l0.map (en κ) := ⟨l0, rfl⟩
    simp only [F, dif_pos h]
    exact congrArg (fun z => en κ (f z)) (List.map_injective_iff.2 (en_inj κ) h.choose_spec)
  obtain ⟨X, ⟨hXa, hXc⟩, -, hX⟩ := hC a ha hne hst F (fun l _ => by
    simp only [F]
    split_ifs <;> exact κ.ord.toZFSet_subset_vonNeumann (en_mem κ _))
  refine ⟨{k | en κ k ∈ X}, le_antisymm ?_ ?_, fun hu => ?_, fun l hl => ?_⟩
  · simpa using mk_set_le {k | en κ k ∈ X}
  · refine hXc.symm.le.trans ?_
    refine mk_le_of_surjective (f := fun k : {k | en κ k ∈ X} =>
      equivShrink _ ⟨en κ k, ZFSet.mem_inter.2 ⟨k.2, en_mem κ k⟩⟩) fun y => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := (equivShrink _).surjective y
    obtain ⟨k, rfl⟩ := en_surj κ (ZFSet.mem_inter.1 hx).2
    exact ⟨⟨k, (ZFSet.mem_inter.1 hx).1⟩, rfl⟩
  · rw [hU] at hXa
    have h1 : X ∩ W = W := by
      ext x
      rw [ZFSet.mem_inter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨k, rfl⟩ := en_surj κ (Ordinal.toZFSet_monotone hWκ.le h)
      have : k ∈ {k | en κ k ∈ X} := by rw [hu]; trivial
      exact this
    rw [h1] at hXa
    have h2 := (ZFSet.mem_sep.1 hXa).2
    rw [hWc] at h2
    exact absurd h2 (not_le.2 aleph0_lt_aleph_one)
  · have h1 := hX (l.map (en κ)) (by simpa using hl)
    rw [hFe] at h1
    exact h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_429400.main := by
  exact ⟨fun _ h1 h2 => OMA_Helpers.part1 h1 h2, fun _ h1 h2 => OMA_Helpers.part2 h1 h2⟩
