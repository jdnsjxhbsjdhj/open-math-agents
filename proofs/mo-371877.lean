import OMAStatements.S_mo_371877

namespace OMA.P_mo_371877

open Cardinal ZFSet OMA.S_mo_371877

universe u

/-! ### The model of sets of rank below kappa + gamma -/

section
variable {k : Cardinal.{u}} (hk : k.IsInaccessible) {a : Ordinal.{u}}

noncomputable def oi (i : Below a) : Ordinal.{u} := Ordinal.ToType.toOrd i

lemma oi_lt {i j : Below a} : oi i < oi j ↔ i < j := Ordinal.ToType.mk.symm.lt_iff_lt

lemma oi_le {i j : Below a} : oi i ≤ oi j ↔ i ≤ j := Ordinal.ToType.mk.symm.le_iff_le

lemma oi_surj {i : Below a} {d : Ordinal.{u}} (h : d < oi i) : ∃ j < i, oi j = d := by
  have hd : d < a := h.trans (Ordinal.ToType.toOrd i).2
  have : oi (Ordinal.ToType.mk ⟨d, hd⟩ : Below a) = d := by simp [oi]
  exact ⟨_, oi_lt.1 (by rwa [this]), this⟩

include hk

lemma succ_lt {r : Ordinal.{u}} (h : r < k.ord) : Order.succ r < k.ord :=
  (isSuccLimit_ord hk.aleph0_lt.le).succ_lt h

lemma mk_mem_lt {N : Type u} {v : N → ZFSet.{u}} (hv : Function.Injective v) {x : ZFSet.{u}}
    (hx : rank x < k.ord) : #{y : N // v y ∈ x} < k := by
  have h1 : Cardinal.lift.{u + 1} #{y : N // v y ∈ x} ≤ Cardinal.lift.{u} #x := by
    apply Cardinal.mk_le_of_injective (α := ULift.{u + 1} {y : N // v y ∈ x})
      (β := ULift.{u} x) (f := fun y => ⟨⟨v y.down.1, y.down.2⟩⟩)
    intro y z h
    have := congrArg (fun w => (ULift.down w).1) h
    exact ULift.ext _ _ (Subtype.ext (hv this))
  rw [cardinalMk_coe_sort, Cardinal.lift_id'.{u, u + 1}, Cardinal.lift_le] at h1
  refine h1.trans_lt (lt_of_le_of_lt (card_mono (subset_vonNeumann_self x)) ?_)
  rw [card_vonNeumann, ← hk.preBeth_ord]
  exact preBeth_strictMono hx

lemma full_model (o : Below a) (ho : oi o = 0) (N : Type u) (v : N → ZFSet.{u})
    (hv : Function.Injective v) (hr : ∀ x, x ∈ Set.range v ↔ ∃ i : Below a, rank x < k.ord + oi i) :
    Model (Below a) o N (fun x y => v x ∈ v y) (fun i x => rank (v x) < k.ord + oi i) := by
  have hdown : ∀ (x : N) (w : ZFSet.{u}), rank w ≤ rank (v x) → ∃ y, v y = w := by
    intro x w h
    obtain ⟨i, hi⟩ := (hr (v x)).1 ⟨x, rfl⟩
    exact (hr w).2 ⟨i, h.trans_lt hi⟩
  have hmem : ∀ (x : N) (w : ZFSet.{u}), w ∈ v x → ∃ y, v y = w := fun x w h =>
    hdown x w (rank_lt_of_mem h).le
  have hget : ∀ (i : Below a) (w : ZFSet.{u}), rank w < k.ord + oi i → ∃ y, v y = w :=
    fun i w h => (hr w).2 ⟨i, h⟩
  have h0 : ∀ r : Ordinal.{u}, r < k.ord + oi o ↔ r < k.ord := fun r => by rw [ho, add_zero]
  have hsep : ∀ (i : Below a) (x : N) (D : N → Prop), rank (v x) < k.ord + oi i →
      ∃ z, rank (v z) < k.ord + oi i ∧ ∀ y, v y ∈ v z ↔ v y ∈ v x ∧ D y := by
    intro i x D hx
    have h1 : rank (ZFSet.sep (fun w => ∃ y, v y = w ∧ D y) (v x)) ≤ rank (v x) :=
      rank_mono fun w hw => (ZFSet.mem_sep.1 hw).1
    obtain ⟨z, hz⟩ := hget i _ (h1.trans_lt hx)
    refine ⟨z, by rw [hz]; exact h1.trans_lt hx, fun y => ?_⟩
    rw [hz, ZFSet.mem_sep]
    refine and_congr_right fun _ => ⟨fun ⟨y', h2, h3⟩ => hv h2 ▸ h3, fun h => ⟨y, rfl, h⟩⟩
  refine ⟨fun i => oi_le.1 (by rw [ho]; exact zero_le), ?_, fun x => (hr (v x)).1 ⟨x, rfl⟩, ?_, ?_, ?_, ?_,
    fun p s i x hx => hsep i x _ hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x hij hx
    exact hx.trans_le (by gcongr; exact oi_le.2 hij)
  · intro i x y hx hy
    have h1 := rank_lt_of_mem hy
    by_cases h2 : rank (v y) < k.ord
    · exact Or.inl ((h0 _).2 h2)
    · have h3 : k.ord ≤ rank (v x) := (not_lt.1 h2).trans h1.le
      obtain ⟨d, hd⟩ := exists_add_of_le h3
      rw [hd] at hx h1
      have h4 : d < oi i := lt_of_add_lt_add_left hx
      obtain ⟨j, hj, rfl⟩ := oi_surj h4
      exact Or.inr ⟨j, hj, h1⟩
  · intro x y h
    apply hv
    ext w
    constructor
    · intro hw; obtain ⟨z, rfl⟩ := hmem x w hw; exact (h z).1 hw
    · intro hw; obtain ⟨z, rfl⟩ := hmem y w hw; exact (h z).2 hw
  · rintro p s ⟨y, hy⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (InvImage.wf v ZFSet.mem_wf)
      {y | Sat _ _ (Function.update s 0 y) p} ⟨y, hy⟩
    exact ⟨m, hm, fun z hz h => hmin z h hz⟩
  · intro p s i j hij
    let D : N → Prop := fun y => Sat (fun x y => v x ∈ v y)
      (fun (i : Below a) x => rank (v x) < k.ord + oi i) (Function.update s 0 y) p
    have h1 : rank (ZFSet.sep (fun w => ∃ y, v y = w ∧ D y) (V_ (k.ord + oi i))) < k.ord + oi j := by
      refine lt_of_le_of_lt (subset_vonNeumann.1 fun w hw => (ZFSet.mem_sep.1 hw).1) ?_
      exact (add_lt_add_iff_left _).2 (oi_lt.2 hij)
    obtain ⟨z, hz⟩ := hget j _ h1
    refine ⟨z, by rw [hz]; exact h1, fun y => ?_⟩
    rw [hz, ZFSet.mem_sep, mem_vonNeumann]
    exact and_congr_right fun _ => ⟨fun ⟨y', h2, h3⟩ => hv h2 ▸ h3, fun h => ⟨y, rfl, h⟩⟩
  · intro x y hx hy
    rw [h0] at hx hy
    have h1 : rank ({v x, v y} : ZFSet.{u}) < k.ord := by
      rw [rank_pair]; exact max_lt (succ_lt hk hx) (succ_lt hk hy)
    obtain ⟨z, hz⟩ := hget o _ ((h0 _).2 h1)
    refine ⟨z, by rw [hz]; exact (h0 _).2 h1, fun w => ?_⟩
    rw [hz, ZFSet.mem_pair, hv.eq_iff, hv.eq_iff]
  · intro i x hx
    have h1 := (rank_sUnion_le (v x)).trans_lt hx
    obtain ⟨z, hz⟩ := hget i _ h1
    refine ⟨z, by rw [hz]; exact h1, fun w => ?_⟩
    rw [hz, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨y, hy, hw⟩
      obtain ⟨y, rfl⟩ := hmem x y hy
      exact ⟨y, hy, hw⟩
    · rintro ⟨y, hy, hw⟩; exact ⟨_, hy, hw⟩
  · intro x hx
    rw [h0] at hx
    have h1 : rank (ZFSet.powerset (v x)) < k.ord := by rw [rank_powerset]; exact succ_lt hk hx
    obtain ⟨z, hz⟩ := hget o _ ((h0 _).2 h1)
    refine ⟨z, by rw [hz]; exact (h0 _).2 h1, fun y => ?_⟩
    rw [hz, ZFSet.mem_powerset]
    constructor
    · intro h w hw; exact h hw
    · intro h w hw
      obtain ⟨w, rfl⟩ := hmem y w hw
      exact h w hw
  · have h1 : rank Ordinal.omega0.{u}.toZFSet < k.ord := by
      rw [Ordinal.rank_toZFSet]; exact omega0_lt_ord.2 hk.aleph0_lt
    obtain ⟨z, hz⟩ := hget o _ ((h0 _).2 h1)
    refine ⟨z, by rw [hz]; exact (h0 _).2 h1, ?_, fun y hy => ?_⟩
    · obtain ⟨e, he⟩ := hmem z ∅ (by
        rw [hz, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.omega0_pos)
      refine ⟨e, ?_, fun w => by rw [he]; exact ZFSet.notMem_empty _⟩
      rw [he, hz, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.omega0_pos
    · rw [hz] at hy
      obtain ⟨b, hb, hby⟩ := Ordinal.mem_toZFSet_iff.1 hy
      have hb1 : (b + 1).toZFSet ∈ v z := by
        rw [hz, Ordinal.toZFSet_mem_toZFSet_iff]
        simpa using Ordinal.isSuccLimit_omega0.succ_lt hb
      obtain ⟨w, hw⟩ := hmem z _ hb1
      refine ⟨w, by rw [hw]; exact hb1, fun t => ?_⟩
      rw [hw, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff, hby, hv.eq_iff, or_comm]
  · intro p s x hx hfun hval
    let R : N → N → Prop := fun y z => Sat (fun x y => v x ∈ v y)
      (fun (i : Below a) x => rank (v x) < k.ord + oi i) (Function.update (Function.update s 0 y) 1 z) p
    rw [h0] at hx
    have hA := mk_mem_lt hk hv hx
    have hg : ∀ y : {y : N // v y ∈ v x}, ∃ r < k.ord, ∀ z, R y.1 z → rank (v z) = r := by
      intro y
      by_cases h : ∃ z, R y.1 z
      · obtain ⟨z, hz⟩ := h
        exact ⟨_, (h0 _).1 (hval y.1 y.2 z hz), fun z' hz' => by rw [hfun y.1 y.2 z' z hz' hz]⟩
      · exact ⟨0, hk.isRegular.ord_pos, fun z hz => absurd ⟨z, hz⟩ h⟩
    choose g hg1 hg2 using hg
    have hsup : ⨆ y, g y + 1 < k.ord :=
      Ordinal.iSup_add_one_lt_of_lt_cof (by rw [hk.isRegular.cof_ord]; exact hA) hg1
    have h1 : rank (ZFSet.sep (fun w => ∃ y z, v y ∈ v x ∧ v z = w ∧ R y z) (V_ k.ord)) < k.ord := by
      refine lt_of_le_of_lt (rank_le_iff.2 ?_) hsup
      intro w hw
      obtain ⟨_, y, z, hy, rfl, hz⟩ := ZFSet.mem_sep.1 hw
      rw [hg2 ⟨y, hy⟩ z hz]
      exact Ordinal.lt_iSup_add_one g ⟨y, hy⟩
    obtain ⟨b, hb⟩ := hget o _ ((h0 _).2 h1)
    refine ⟨b, by rw [hb]; exact (h0 _).2 h1, fun z => ?_⟩
    rw [hb, ZFSet.mem_sep, mem_vonNeumann]
    constructor
    · rintro ⟨_, y, z', hy, h2, h3⟩
      exact ⟨y, hy, hv h2 ▸ h3⟩
    · rintro ⟨y, hy, h3⟩
      exact ⟨(h0 _).1 (hval y hy z h3), y, z, hy, rfl, h3⟩
  · intro i x hx hne hdis
    choose f hf using hne
    have h1 : rank (ZFSet.sep (fun w => ∃ y, ∃ h : v y ∈ v x, v (f y h) = w) (⋃₀ (v x))) < k.ord + oi i :=
      ((rank_mono fun w hw => (ZFSet.mem_sep.1 hw).1).trans (rank_sUnion_le (v x))).trans_lt hx
    obtain ⟨c, hc⟩ := hget i _ h1
    refine ⟨c, by rw [hc]; exact h1, fun y hy => ⟨f y hy, ?_, hf y hy, fun w hw hwy => ?_⟩⟩
    · rw [hc, ZFSet.mem_sep, ZFSet.mem_sUnion]
      exact ⟨⟨_, hy, hf y hy⟩, y, hy, rfl⟩
    · rw [hc, ZFSet.mem_sep] at hw
      obtain ⟨_, y', hy', h2⟩ := hw
      have h3 := hv h2
      subst h3
      have := hdis y' y _ hy' hy (hf y' hy') hwy
      subst this
      rfl

end

/-! ### Small elementary substructures -/

/-- Closing the empty set under a small family of finitary operations gives a small set. -/
lemma hull {X J : Type u} (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (hJ : #J ≤ c) (op : J → List X → X) :
    ∃ H : Set X, #H ≤ c ∧ ∀ (t : J) (l : List X), (∀ x ∈ l, x ∈ H) → op t l ∈ H := by
  let step : Set X → Set X := fun A => A ∪ Set.range fun q : J × List A => op q.1 (q.2.map Subtype.val)
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℕ → Set X, A 0 = ∅ ∧ ∀ n, A (n + 1) = step (A n) :=
    ⟨fun n => step^[n] ∅, rfl, fun n => Function.iterate_succ_apply' step n ∅⟩
  have hcard : ∀ n, #(A n) ≤ c := by
    intro n
    induction n with
    | zero => rw [hA0]; simp
    | succ n ih =>
      rw [hA]
      refine (mk_union_le _ _).trans (add_le_of_le hc ih (mk_range_le.trans ?_))
      rw [mk_prod, lift_id, lift_id]
      have h1 : #(List (A n)) ≤ c := (mk_list_le_max _).trans (max_le hc ih)
      exact (mul_le_mul' hJ h1).trans (mul_eq_self hc).le
  have hmono : Monotone A := monotone_nat_of_le_succ fun n => by
    rw [hA]; exact Set.subset_union_left
  refine ⟨⋃ n : ULift.{u} ℕ, A n.down, ?_, fun t l hl => ?_⟩
  · have h1 : #(⋃ n : ULift.{u} ℕ, A n.down) ≤ #(ULift.{u} ℕ) * ⨆ n : ULift.{u} ℕ, #(A n.down) :=
      mk_iUnion_le fun n : ULift.{u} ℕ => A n.down
    have h2 : #(ULift.{u} ℕ) ≤ c := by simpa using hc
    have h3 : ⨆ n : ULift.{u} ℕ, #(A n.down) ≤ c := ciSup_le' fun n => hcard n.down
    have h4 : c * c = c := mul_eq_self hc
    calc _ ≤ _ := h1
      _ ≤ c * c := mul_le_mul' h2 h3
      _ = c := h4
  · have : ∃ n, ∀ x ∈ l, x ∈ A n := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons x l ih =>
        obtain ⟨n, hn⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hl x List.mem_cons_self)
        refine ⟨max n m.down, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hmono (le_max_right _ _) hm
        · exact hmono (le_max_left _ _) (hn y hy)
    obtain ⟨n, hn⟩ := this
    refine Set.mem_iUnion.2 ⟨⟨n + 1⟩, ?_⟩
    show _ ∈ A (n + 1)
    rw [hA]
    refine Or.inr ⟨(t, l.attach.map fun x => ⟨x.1, hn x.1 x.2⟩), ?_⟩
    simp

lemma mk_fm (I : Type u) : #(Fm I) ≤ max ℵ₀ #I := by
  by_cases hI : Nonempty I
  swap
  · have : IsEmpty I := not_nonempty_iff.1 hI
    obtain ⟨H, h1, h2⟩ := hull (X := Fm I) (J := ULift.{u} (ℕ × ℕ × ℕ)) ℵ₀ le_rfl (by simp) fun t l =>
      match t.down with
      | (0, m, n) => .mem m n
      | (1, m, n) => .eq m n
      | (2, _, _) => .neg (l.getD 0 (.mem 0 0))
      | (3, _, _) => .and (l.getD 0 (.mem 0 0)) (l.getD 1 (.mem 0 0))
      | (_, m, _) => .all m (l.getD 0 (.mem 0 0))
    have h3 : ∀ p, p ∈ H := by
      intro p
      induction p with
      | mem m n => exact h2 ⟨(0, m, n)⟩ [] (by simp)
      | eq m n => exact h2 ⟨(1, m, n)⟩ [] (by simp)
      | lev i n => exact isEmptyElim i
      | neg p ih => exact h2 ⟨(2, 0, 0)⟩ [p] (by simpa using ih)
      | and p q ih1 ih2 => exact h2 ⟨(3, 0, 0)⟩ [p, q] (by simpa using ⟨ih1, ih2⟩)
      | all m p ih => exact h2 ⟨(4, m, 0)⟩ [p] (by simpa using ih)
    have h4 : H = Set.univ := Set.eq_univ_of_forall h3
    rw [h4, mk_univ] at h1
    exact h1.trans (le_max_left _ _)
  · obtain ⟨H, h1, h2⟩ := hull (X := Fm I) (J := (ℕ × ℕ × ℕ) × I) (max ℵ₀ #I) (le_max_left _ _) (by
        rw [mk_prod]
        simp only [mk_prod, mk_nat, lift_aleph0, aleph0_mul_aleph0, lift_uzero]
        exact (mul_le_max _ _).trans (by simp)) fun t l =>
      match t with
      | ((0, m, n), _) => .mem m n
      | ((1, m, n), _) => .eq m n
      | ((2, _, _), _) => .neg (l.getD 0 (.mem 0 0))
      | ((3, _, _), _) => .and (l.getD 0 (.mem 0 0)) (l.getD 1 (.mem 0 0))
      | ((4, n, _), i) => .lev i n
      | ((_, m, _), _) => .all m (l.getD 0 (.mem 0 0))
    have i0 := hI.some
    have h3 : ∀ p, p ∈ H := by
      intro p
      induction p with
      | mem m n => exact h2 ((0, m, n), i0) [] (by simp)
      | eq m n => exact h2 ((1, m, n), i0) [] (by simp)
      | lev i n => exact h2 ((4, n, 0), i) [] (by simp)
      | neg p ih => exact h2 ((2, 0, 0), i0) [p] (by simpa using ih)
      | and p q ih1 ih2 => exact h2 ((3, 0, 0), i0) [p, q] (by simpa using ⟨ih1, ih2⟩)
      | all m p ih => exact h2 ((5, m, 0), i0) [p] (by simpa using ih)
    have h4 : H = Set.univ := Set.eq_univ_of_forall h3
    rwa [h4, mk_univ] at h1

/-- A bound for the variables of a formula. -/
def bd {I : Type u} : Fm I → ℕ
  | .mem m n => max m n + 1
  | .eq m n => max m n + 1
  | .lev _ n => n + 1
  | .neg p => bd p
  | .and p q => max (bd p) (bd q)
  | .all _ p => bd p

section
variable {I N : Type u} {E : N → N → Prop} {S : I → N → Prop}

lemma agree (p : Fm I) : ∀ s t : ℕ → N, (∀ n < bd p, s n = t n) → (Sat E S s p ↔ Sat E S t p) := by
  induction p with
  | mem m n => intro s t h; simp only [Sat, h m (by simp only [bd]; omega), h n (by simp only [bd]; omega)]
  | eq m n => intro s t h; simp only [Sat, h m (by simp only [bd]; omega), h n (by simp only [bd]; omega)]
  | lev i n => intro s t h; simp only [Sat, h n (by simp [bd])]
  | neg p ih => intro s t h; simp only [Sat, ih s t h]
  | and p q ih1 ih2 =>
    intro s t h
    simp only [Sat, ih1 s t fun n hn => h n (lt_max_of_lt_left hn), ih2 s t fun n hn => h n (lt_max_of_lt_right hn)]
  | all m p ih =>
    intro s t h
    simp only [Sat]
    refine forall_congr' fun x => ih _ _ fun n hn => ?_
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [Function.update_of_ne hnm, Function.update_of_ne hnm]; exact h n hn

lemma agree_up {p : Fm I} {s t : ℕ → N} (h : ∀ n < bd p, s n = t n) (m : ℕ) (x : N) :
    ∀ n < bd p, Function.update s m x n = Function.update t m x n := by
  intro n hn
  by_cases hnm : n = m
  · subst hnm; simp
  · rw [Function.update_of_ne hnm, Function.update_of_ne hnm]; exact h n hn

/-- The functional part of the relation defined by p, with values in the o-sets. -/
def Fn (E : N → N → Prop) (S : I → N → Prop) (o : I) (p : Fm I) (s : ℕ → N) (x y : N) : Prop :=
  Sat E S (Function.update (Function.update s 0 x) 1 y) p ∧ S o y ∧
    ∀ z, Sat E S (Function.update (Function.update s 0 x) 1 z) p → z = y

/-- The witnesses under which the submodel is closed. -/
def W (E : N → N → Prop) (S : I → N → Prop) (o : I) (p : Fm I) (m : ℕ) (i j : I) (a b : N) (s : ℕ → N) (x : N) :
    ℕ → Prop
  | 0 => ¬ Sat E S (Function.update s m x) p
  | 1 => S j x ∧ ∀ y, E y x ↔ S i y ∧ Sat E S (Function.update s 0 y) p
  | 2 => S i x ∧ ∀ y, E y x ↔ E y a ∧ Sat E S (Function.update s 0 y) p
  | 3 => S o x ∧ ∀ y, E y x ↔ ∃ z, E z a ∧ Fn E S o p s z y
  | 4 => x ≠ b ∧ Sat E S (Function.update (Function.update s 0 a) 1 x) p
  | _ => E x a ∧ Fn E S o p s x b

lemma W_congr {o : I} {p : Fm I} {m : ℕ} {i j : I} {a b : N} {s t : ℕ → N}
    (h : ∀ n < bd p, s n = t n) (x : N) (c : ℕ) :
    W E S o p m i j a b s x c ↔ W E S o p m i j a b t x c := by
  have h1 : ∀ m x, Sat E S (Function.update s m x) p ↔ Sat E S (Function.update t m x) p :=
    fun m x => agree p _ _ (agree_up h m x)
  have h2 : ∀ x y, Sat E S (Function.update (Function.update s 0 x) 1 y) p ↔
      Sat E S (Function.update (Function.update t 0 x) 1 y) p :=
    fun x y => agree p _ _ (agree_up (agree_up h 0 x) 1 y)
  have h3 : ∀ x y, Fn E S o p s x y ↔ Fn E S o p t x y := fun x y => by simp only [Fn, h2]
  unfold W
  split <;> simp only [h1, h2, h3]

lemma exists_closed (o : I) (d : N) : ∃ H : Set N, H.Nonempty ∧ #H ≤ max ℵ₀ #I ∧
    ∀ (c : ℕ) (p : Fm I) (m : ℕ) (i j : I) (a b : N) (s : ℕ → N), a ∈ H → b ∈ H → (∀ n, s n ∈ H) →
      (∃ x, W E S o p m i j a b s x c) → ∃ x ∈ H, W E S o p m i j a b s x c := by
  classical
  have hI : #((ℕ × ℕ) × (Fm I × I × I)) ≤ max ℵ₀ #I := by
    have hc := le_max_left ℵ₀ #I
    have h1 : #(I × I) ≤ max ℵ₀ #I := by
      have h3 : #(I × I) = #I * #I := by simp
      rw [h3]
      exact (mul_le_mul' (le_max_right _ _) (le_max_right _ _)).trans (mul_eq_self hc).le
    have h2 : #(Fm I × I × I) ≤ max ℵ₀ #I := by
      rw [mk_prod, lift_id, lift_id]
      exact (mul_le_mul' (mk_fm I) h1).trans (mul_eq_self hc).le
    rw [mk_prod]
    refine (mul_le_mul' (b := max ℵ₀ #I) (by simp) (by simpa using h2)).trans (mul_eq_self hc).le
  have : Nonempty N := ⟨d⟩
  let sq : List N → ℕ → N := fun l n => l.getD (n + 2) d
  obtain ⟨H, h1, h2⟩ := hull (X := N) (J := (ℕ × ℕ) × (Fm I × I × I)) (max ℵ₀ #I) (le_max_left _ _) hI
    fun t l => Classical.epsilon fun x =>
      W E S o t.2.1 t.1.2 t.2.2.1 t.2.2.2 (l.getD 0 d) (l.getD 1 d) (sq l) x t.1.1
  refine ⟨H, ⟨_, h2 ((0, 0), .mem 0 0, o, o) [] (by simp)⟩, h1, fun c p m i j a b s ha hb hs hex => ?_⟩
  let l : List N := a :: b :: (List.range (bd p)).map s
  have hl : ∀ x ∈ l, x ∈ H := by
    intro x hx
    simp only [l, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨n, _, rfl⟩
    · exact ha
    · exact hb
    · exact hs n
  have hag : ∀ n < bd p, s n = sq l n := by
    intro n hn
    simp [sq, l, List.getD, hn]
  refine ⟨_, h2 ((c, m), p, i, j) l hl, ?_⟩
  obtain ⟨x, hx⟩ := hex
  have := Classical.epsilon_spec (p := fun x => W E S o p m i j a b (sq l) x c)
    ⟨x, (W_congr hag x c).1 hx⟩
  exact (W_congr hag _ c).2 this

end

def imp {I : Type u} (p q : Fm I) : Fm I := .neg (.and p (.neg q))
def iff {I : Type u} (p q : Fm I) : Fm I := .and (imp p q) (imp q p)
def ex {I : Type u} (n : ℕ) (p : Fm I) : Fm I := .neg (.all n (.neg p))
def or {I : Type u} (p q : Fm I) : Fm I := .neg (.and (.neg p) (.neg q))

section
variable {I N : Type u} {E : N → N → Prop} {S : I → N → Prop}

lemma sat_imp {s : ℕ → N} {p q : Fm I} : Sat E S s (imp p q) ↔ (Sat E S s p → Sat E S s q) := by
  simp [imp, Sat]
lemma sat_iff {s : ℕ → N} {p q : Fm I} : Sat E S s (iff p q) ↔ (Sat E S s p ↔ Sat E S s q) := by
  simp only [iff, Sat, sat_imp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
lemma sat_or {s : ℕ → N} {p q : Fm I} : Sat E S s (or p q) ↔ (Sat E S s p ∨ Sat E S s q) := by
  simp only [or, Sat]; tauto
lemma sat_ex {s : ℕ → N} {n : ℕ} {p : Fm I} :
    Sat E S s (ex n p) ↔ ∃ x, Sat E S (Function.update s n x) p := by simp [ex, Sat]

def fExt : Fm I := .all 0 (.all 1 (imp (.all 2 (iff (.mem 2 0) (.mem 2 1))) (.eq 0 1)))
def fPair (o : I) : Fm I := .all 0 (.all 1 (imp (.lev o 0) (imp (.lev o 1) (ex 2 (.and (.lev o 2)
  (.all 3 (iff (.mem 3 2) (or (.eq 3 0) (.eq 3 1)))))))))
def fUnion (i : I) : Fm I := .all 0 (imp (.lev i 0) (ex 2 (.and (.lev i 2)
  (.all 3 (iff (.mem 3 2) (ex 4 (.and (.mem 4 0) (.mem 3 4))))))))
def fPower (o : I) : Fm I := .all 0 (imp (.lev o 0) (ex 2 (.and (.lev o 2)
  (.all 3 (iff (.mem 3 2) (.all 4 (imp (.mem 4 3) (.mem 4 0))))))))
def fInf (o : I) : Fm I := ex 0 (.and (.lev o 0) (.and (ex 1 (.and (.mem 1 0) (.all 2 (.neg (.mem 2 1)))))
  (.all 1 (imp (.mem 1 0) (ex 3 (.and (.mem 3 0) (.all 2 (iff (.mem 2 3) (or (.mem 2 1) (.eq 2 1))))))))))
def fChoice (i : I) : Fm I := .all 0 (imp (.lev i 0) (imp (.all 1 (imp (.mem 1 0) (ex 2 (.mem 2 1))))
  (imp (.all 1 (.all 2 (.all 3 (imp (.mem 1 0) (imp (.mem 2 0) (imp (.mem 3 1) (imp (.mem 3 2) (.eq 1 2))))))))
    (ex 4 (.and (.lev i 4) (.all 1 (imp (.mem 1 0) (ex 3 (.and (.mem 3 4) (.and (.mem 3 1)
      (.all 2 (imp (.mem 2 4) (imp (.mem 2 1) (.eq 2 3)))))))))))))) 

variable (s : ℕ → N)

lemma sExt : Sat E S s fExt ↔ ∀ x y, (∀ z, E z x ↔ E z y) → x = y := by
  simp [fExt, Sat, sat_imp, sat_iff, Function.update_apply]
lemma sPair (o : I) : Sat E S s (fPair o) ↔
    ∀ x y, S o x → S o y → ∃ z, S o z ∧ ∀ w, E w z ↔ w = x ∨ w = y := by
  simp [fPair, Sat, sat_imp, sat_iff, sat_or, sat_ex, Function.update_apply]
lemma sUnion (i : I) : Sat E S s (fUnion i) ↔
    ∀ x, S i x → ∃ z, S i z ∧ ∀ w, E w z ↔ ∃ y, E y x ∧ E w y := by
  simp [fUnion, Sat, sat_imp, sat_iff, sat_ex, Function.update_apply]
lemma sPower (o : I) : Sat E S s (fPower o) ↔
    ∀ x, S o x → ∃ z, S o z ∧ ∀ y, E y z ↔ ∀ w, E w y → E w x := by
  simp [fPower, Sat, sat_imp, sat_iff, sat_ex, Function.update_apply]
lemma sInf (o : I) : Sat E S s (fInf o) ↔ ∃ x, S o x ∧ (∃ e, E e x ∧ ∀ z, ¬ E z e) ∧
    ∀ y, E y x → ∃ w, E w x ∧ ∀ z, E z w ↔ E z y ∨ z = y := by
  simp [fInf, Sat, sat_imp, sat_iff, sat_or, sat_ex, Function.update_apply]
lemma sChoice (i : I) : Sat E S s (fChoice i) ↔ ∀ x, S i x → (∀ y, E y x → ∃ z, E z y) →
    (∀ y w z, E y x → E w x → E z y → E z w → y = w) →
    ∃ c, S i c ∧ ∀ y, E y x → ∃ z, E z c ∧ E z y ∧ ∀ w, E w c → E w y → w = z := by
  simp [fChoice, Sat, sat_imp, sat_ex, Function.update_apply]

end

lemma submodel {I N : Type u} [LinearOrder I] {o : I} {E : N → N → Prop} {S : I → N → Prop}
    (hN : Model I o N E S) (hE : WellFounded E) :
    ∃ (H : Type u) (E' : H → H → Prop) (S' : I → H → Prop), #H ≤ max ℵ₀ #I ∧ Model I o H E' S' := by
  obtain ⟨d, _⟩ := hN.infinity
  obtain ⟨H, ⟨e, he⟩, hcard, hcl⟩ := exists_closed (E := E) (S := S) o d
  let E' : H → H → Prop := fun x y => E x.1 y.1
  let S' : I → H → Prop := fun i x => S i x.1
  have hup : ∀ (s : ℕ → H) m (x : H), (fun n => (Function.update s m x n).1) =
      Function.update (fun n => (s n).1) m x.1 := by
    intro s m x
    funext n
    by_cases h : n = m
    · subst h; simp
    · simp [Function.update_of_ne h]
  have el : ∀ (p : Fm I) (s : ℕ → H), Sat E' S' s p ↔ Sat E S (fun n => (s n).1) p := by
    intro p
    induction p with
    | mem m n => intro s; rfl
    | eq m n => intro s; exact Subtype.ext_iff
    | lev i n => intro s; rfl
    | neg p ih => intro s; simp only [Sat, ih]
    | and p q ih1 ih2 => intro s; simp only [Sat, ih1, ih2]
    | all m p ih =>
      intro s
      simp only [Sat, ih, hup]
      constructor
      · intro h
        by_contra hcon
        push Not at hcon
        obtain ⟨x, hx, h2⟩ := hcl 0 p m o o e e (fun n => (s n).1) he he (fun n => (s n).2) hcon
        exact h2 (h ⟨x, hx⟩)
      · intro h x; exact h x.1
  have el1 : ∀ (p : Fm I) (s : ℕ → H) (x : H), Sat E' S' (Function.update s 0 x) p ↔
      Sat E S (Function.update (fun n => (s n).1) 0 x.1) p := fun p s x => by rw [el, hup]
  have el2 : ∀ (p : Fm I) (s : ℕ → H) (x y : H), Sat E' S' (Function.update (Function.update s 0 x) 1 y) p ↔
      Sat E S (Function.update (Function.update (fun n => (s n).1) 0 x.1) 1 y.1) p := fun p s x y => by
    rw [el, hup, hup]
  let e0 : ℕ → H := fun _ => ⟨e, he⟩
  refine ⟨H, E', S', hcard, ?_⟩
  refine ⟨hN.least, fun i j x h => hN.mono i j x.1 h, fun x => hN.cover x.1,
    fun i x y h1 h2 => hN.elem i x.1 y.1 h1 h2,
    (sExt e0).1 ((el _ _).2 ((sExt _).2 hN.ext)), ?_, ?_, ?_,
    (sPair e0 o).1 ((el _ _).2 ((sPair _ o).2 hN.pairing)),
    fun i => (sUnion e0 i).1 ((el _ _).2 ((sUnion _ i).2 (hN.union i))),
    (sPower e0 o).1 ((el _ _).2 ((sPower _ o).2 hN.power)),
    (sInf e0 o).1 ((el _ _).2 ((sInf _ o).2 hN.infinity)), ?_,
    fun i => (sChoice e0 i).1 ((el _ _).2 ((sChoice _ i).2 (hN.choice i)))⟩
  · rintro p s ⟨y, hy⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (InvImage.wf (Subtype.val : H → N) hE)
      {y | Sat E' S' (Function.update s 0 y) p} ⟨y, hy⟩
    exact ⟨m, hm, fun z hz h => hmin z h hz⟩
  · intro p s i j hij
    obtain ⟨x, hx, h1, h2⟩ := hcl 1 p 0 i j e e (fun n => (s n).1) he he (fun n => (s n).2)
      (hN.comprehension p _ i j hij)
    exact ⟨⟨x, hx⟩, h1, fun y => by rw [el1]; exact h2 y.1⟩
  · intro p s i a ha
    obtain ⟨x, hx, h1, h2⟩ := hcl 2 p 0 i o a.1 e (fun n => (s n).1) a.2 he (fun n => (s n).2)
      (hN.separation p _ i a.1 ha)
    exact ⟨⟨x, hx⟩, h1, fun y => by rw [el1]; exact h2 y.1⟩
  · intro p s a ha hfun hval
    set t : ℕ → N := fun n => (s n).1 with ht
    have hts : ∀ n, t n ∈ H := fun n => (s n).2
    -- the image under the functional part of the relation exists in N
    have hset : ∃ b, S o b ∧ ∀ y, E y b ↔ ∃ x, E x a.1 ∧ Fn E S o p t x y := by
      -- a formula for the functional part
      let k := bd p + 2
      let q : Fm I := .and p (.and (.lev o 1) (.all k (imp (ex 1 (.and (.eq 1 k) p)) (.eq k 1))))
      have hq : ∀ x y, Sat E S (Function.update (Function.update t 0 x) 1 y) q ↔ Fn E S o p t x y := by
        intro x y
        have hk1 : (1 : ℕ) ≠ k := by omega
        have key : ∀ z, Sat E S (Function.update (Function.update (Function.update (Function.update t 0 x) 1 y)
            k z) 1 z) p ↔ Sat E S (Function.update (Function.update t 0 x) 1 z) p := by
          intro z
          apply agree
          intro n hn
          have hnk : n ≠ k := by omega
          by_cases h1 : n = 1
          · subst h1; simp
          · rw [Function.update_of_ne h1, Function.update_of_ne hnk, Function.update_of_ne h1,
              Function.update_of_ne h1]
        simp only [q, Sat, sat_imp, sat_ex, Function.update_self, Function.update_of_ne hk1,
          Function.update_of_ne hk1.symm, Fn]
        refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun z => ?_
        constructor
        · intro h h2; exact h ⟨z, rfl, (key z).2 h2⟩
        · rintro h ⟨w, rfl, h2⟩; exact h ((key w).1 h2)
      obtain ⟨b, h1, h2⟩ := hN.replacement q t a.1 ha
        (fun x _ y z hy hz => by
          rw [hq] at hy hz
          exact hz.2.2 y hy.1)
        (fun x _ y hy => ((hq x y).1 hy).2.1)
      exact ⟨b, h1, fun y => by rw [h2]; simp only [hq]⟩
    obtain ⟨b, hb, h1, h2⟩ := hcl 3 p 0 o o a.1 e t a.2 he hts hset
    refine ⟨⟨b, hb⟩, h1, fun y => ?_⟩
    have h3 : E' y ⟨b, hb⟩ ↔ ∃ x, E x a.1 ∧ Fn E S o p t x y.1 := h2 y.1
    rw [h3]
    constructor
    · intro hex
      obtain ⟨x, hx, h4, h5⟩ := hcl 5 p 0 o o a.1 y.1 t a.2 y.2 hts hex
      exact ⟨⟨x, hx⟩, h4, (el2 p s ⟨x, hx⟩ y).2 h5.1⟩
    · rintro ⟨x, hx, h4⟩
      refine ⟨x.1, hx, (el2 p s x y).1 h4, hval x hx y h4, ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz, hzz⟩ := hcon
      obtain ⟨w, hw, h5, h6⟩ := hcl 4 p 0 o o x.1 y.1 t x.2 y.2 hts ⟨z, hzz, hz⟩
      exact h5 (congrArg Subtype.val (hfun x hx ⟨w, hw⟩ y ((el2 p s x ⟨w, hw⟩).2 h6) h4))

theorem main : ∀ (k : Cardinal.{u}) (a : Ordinal.{u}), k.IsInaccessible → 0 < a → ∃ o : Below a,
    -- 1. the sets of rank below kappa + i, for i < a, form a model
    (∃ (N : Type u) (v : N → ZFSet.{u}), Function.Injective v ∧
      (∀ x, x ∈ Set.range v ↔ ∃ i : Below a, rank x < k.ord + (Ordinal.ToType.toOrd i : Ordinal.{u})) ∧
      Model (Below a) o N (fun x y => v x ∈ v y)
        (fun i x => rank (v x) < k.ord + (Ordinal.ToType.toOrd i : Ordinal.{u}))) ∧
    -- 2. there is a small model, of size less than kappa if a is less than kappa
    ∃ (N : Type u) (E : N → N → Prop) (S : Below a → N → Prop), Model (Below a) o N E S ∧
      #N ≤ max ℵ₀ a.card ∧ (a < k.ord → #N < k) := by
  intro k a hk ha
  let o : Below a := Ordinal.ToType.mk ⟨0, ha⟩
  have ho : oi o = 0 := by simp [oi, o]
  let X : Set ZFSet.{u} := {x | ∃ i : Below a, rank x < k.ord + oi i}
  have hX : Small.{u} X := by
    have h1 : ∀ x : X, x.1 ∈ V_ (k.ord + a) := by
      rintro ⟨x, i, hi⟩
      exact mem_vonNeumann.2 (hi.trans ((add_lt_add_iff_left _).2 (Ordinal.ToType.toOrd i).2))
    exact small_of_injective (f := fun x : X => (⟨x.1, h1 x⟩ : (V_ (k.ord + a) : ZFSet.{u})))
      fun x y h => Subtype.ext (congrArg (fun z => z.1) h)
  let v : Shrink.{u} X → ZFSet.{u} := fun x => ((equivShrink X).symm x).1
  have hv : Function.Injective v := fun x y h => (equivShrink X).symm.injective (Subtype.ext h)
  have hr : ∀ x, x ∈ Set.range v ↔ ∃ i : Below a, rank x < k.ord + oi i := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩; exact ((equivShrink X).symm y).2
    · intro h; exact ⟨equivShrink X ⟨x, h⟩, by simp [v]⟩
  have hM := full_model hk o ho _ v hv hr
  refine ⟨o, ⟨_, v, hv, hr, hM⟩, ?_⟩
  obtain ⟨H, E, S, h1, h2⟩ := submodel hM (InvImage.wf v ZFSet.mem_wf)
  rw [mk_toType] at h1
  exact ⟨H, E, S, h2, h1, fun h => h1.trans_lt (max_lt hk.aleph0_lt (lt_ord.1 h))⟩

end OMA.P_mo_371877

theorem OMA.solution : type_of% @OMA.S_mo_371877.main := by
  exact OMA.P_mo_371877.main
