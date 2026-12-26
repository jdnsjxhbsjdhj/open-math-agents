import OMAStatements.S_mo_489366
import Mathlib

open Cardinal Ordinal
open OMA.S_mo_489366

namespace OMA_Helpers

theorem lr_trans {x y : ZFSet.{0}} (hx : x ∈ LR) (hy : y ∈ x) : y ∈ LR := by
  obtain ⟨a, ha⟩ := hx
  rw [Level] at ha
  rcases ha with ha | ⟨b, hb, n, φ, p, h⟩
  · refine ⟨0, ?_⟩
    rw [Level]
    left
    exact (ZFSet.isTransitive_vonNeumann _) x ha hy
  · obtain ⟨hy', _⟩ := (h y).1 hy
    exact ⟨b, hy'⟩

abbrev R := Set (ℕ × ℕ) × ℕ

theorem hc_enum (x : ZFSet.{0}) (hx : HereditarilyCountable x) :
    ∃ q : (ℕ → ZFSet.{0}) × ℕ, (∀ n, ∀ y ∈ q.1 n, ∃ m, q.1 m = y) ∧ q.1 q.2 = x := by
  obtain ⟨t, ht, hxt, hc⟩ := hx
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨x, hxt⟩
  have hm : ∀ y, y ∈ t ↔ ∃ m, e m = y := fun y => by
    have := Set.ext_iff.1 he y
    simpa using this
  obtain ⟨k, hk⟩ := (hm x).1 hxt
  exact ⟨(e, k), fun n y hy => (hm y).1 (ht _ ((hm _).2 ⟨n, rfl⟩) hy), hk⟩

theorem exists_K : ∃ K : ZFSet.{0} → R, ∀ x y, HereditarilyCountable x →
    HereditarilyCountable y → K x = K y → x = y := by
  classical
  choose! q hq using hc_enum
  refine ⟨fun x => ({p | (q x).1 p.1 ∈ (q x).1 p.2}, (q x).2), fun x y hx hy h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : ∀ m n, (q x).1 m ∈ (q x).1 n ↔ (q y).1 m ∈ (q y).1 n := fun m n =>
    Set.ext_iff.1 h1 (m, n)
  have key : ∀ z, ∀ n, (q x).1 n = z → (q y).1 n = z := by
    intro z
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro n hn
      ext w
      constructor
      · intro hw
        obtain ⟨m, rfl⟩ := (hq y hy).1 n w hw
        have h4 := (h3 m n).2 hw
        rw [hn] at h4
        rw [ih _ h4 m rfl]
        exact h4
      · intro hw
        obtain ⟨m, hm⟩ := (hq x hx).1 n w (hn ▸ hw)
        have h5 := ih w hw m hm
        rw [← h5]
        apply (h3 m n).1
        rw [hm, hn]
        exact hw
  have := key x (q x).2 (hq x hx).2
  rw [h2, (hq y hy).2] at this
  exact this.symm

theorem countable_Iio {a : Ordinal.{0}} (ha : a < ω_ 1) : (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at ha
  rw [← Order.lt_succ_iff, Cardinal.succ_aleph0]
  exact ha

theorem hc_pair {a b : Ordinal.{0}} (ha : a < ω_ 1) (hb : b < ω_ 1) :
    HereditarilyCountable (ZFSet.pair a.toZFSet b.toZFSet) := by
  have hc : Order.succ (max a b) < ω_ 1 :=
    (Cardinal.isSuccLimit_omega 1).succ_lt (max_lt ha hb)
  have ha' : a < Order.succ (max a b) := Order.lt_succ_iff.2 (le_max_left _ _)
  have hb' : b < Order.succ (max a b) := Order.lt_succ_iff.2 (le_max_right _ _)
  set c := Order.succ (max a b)
  refine ⟨insert (ZFSet.pair a.toZFSet b.toZFSet) (insert {a.toZFSet}
    (insert {a.toZFSet, b.toZFSet} c.toZFSet)), ?_, by simp, ?_⟩
  · intro x hx y hy
    simp only [ZFSet.mem_insert_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | hx
    · simp only [ZFSet.pair, ZFSet.mem_pair] at hy
      tauto
    · simp only [ZFSet.mem_singleton] at hy
      subst hy
      simp [ha']
    · simp only [ZFSet.mem_pair] at hy
      rcases hy with rfl | rfl <;> simp [ha', hb']
    · right; right; right
      exact (ZFSet.isOrdinal_toZFSet c).isTransitive x hx hy
  · have : {y | y ∈ c.toZFSet}.Countable := by
      have h : {y | y ∈ c.toZFSet} = Ordinal.toZFSet '' Set.Iio c := by
        ext y; simp [Ordinal.mem_toZFSet_iff]
      rw [h]
      exact (countable_Iio hc).image _
    have h2 := ((this.insert {a.toZFSet, b.toZFSet}).insert {a.toZFSet}).insert
      (ZFSet.pair a.toZFSet b.toZFSet)
    refine h2.mono fun y hy => ?_
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, ZFSet.mem_insert_iff] at hy ⊢
    exact hy

abbrev C := Σ m : ℕ, Σ n : ℕ, setLang.Formula (Fin (m + 1) ⊕ Fin n) × (Fin m → R)

instance (n : ℕ) : Subsingleton (MemSymb n) := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

theorem card_form (α : Type) [Countable α] : #(setLang.Formula α) ≤ ℵ₀ := by
  have h := @FirstOrder.Language.BoundedFormula.card_le setLang α
  have h1 : #(setLang.Formula α) ≤ #(Σ n, setLang.BoundedFormula α n) :=
    Cardinal.mk_le_of_injective (f := fun φ => ⟨0, φ⟩) (by intro x y h; simpa using h)
  refine h1.trans (h.trans ?_)
  haveI : Countable (Σ l, setLang.Functions l) :=
    inferInstanceAs (Countable (Σ _ : ℕ, Empty))
  haveI : Countable (Σ l, setLang.Relations l) :=
    inferInstanceAs (Countable (Σ l : ℕ, MemSymb l))
  have h2 : setLang.card ≤ ℵ₀ := by
    haveI : Countable setLang.Symbols := inferInstanceAs (Countable (_ ⊕ _))
    exact Cardinal.mk_le_aleph0
  simp [h2]

theorem card_C : #C ≤ 𝔠 := by
  have hR : #R = 𝔠 := by simp [R]
  have h1 : ∀ m n : ℕ, #(setLang.Formula (Fin (m + 1) ⊕ Fin n) × (Fin m → R)) ≤ 𝔠 := by
    intro m n
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine (mul_le_mul' ((card_form _).trans aleph0_le_continuum) (?_ : _ ≤ 𝔠)).trans
      continuum_mul_self.le
    rw [← Cardinal.power_def, hR]
    calc 𝔠 ^ #(Fin m) ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left continuum_ne_zero mk_le_aleph0
      _ = 𝔠 := continuum_power_aleph0
  have h2 : ∀ {β : ℕ → Type}, (∀ n, #(β n) ≤ 𝔠) → #(Σ n, β n) ≤ 𝔠 := by
    intro β h
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => 𝔠) h).trans ?_
    simp
  exact h2 fun m => h2 fun n => h1 m n

def HasCode (I : Set Ordinal.{0}) (K : ZFSet.{0} → R) (x : ZFSet.{0}) (c : C) : Prop :=
  ∃ (p : Fin c.1 → LR) (i : Fin c.2.1 → LR) (a : Fin c.2.1 → Ordinal.{0}),
    (∀ k, HereditarilyCountable (p k).1) ∧ (∀ k, K (p k).1 = c.2.2.2 k) ∧
    StrictMono a ∧ (∀ k, a k ∈ I ∧ (i k).1 = (a k).toZFSet) ∧
    ∀ z : LR, z.1 ∈ x ↔ c.2.2.1.Realize (Sum.elim (Fin.cons z p) i)

theorem sharp_codes (h : SharpOfReals) : ∃ H : ZFSet.{0} → C → Prop,
    (∀ x ∈ LR, ∃ c, H x c) ∧ ∀ x ∈ LR, ∀ y ∈ LR, ∀ c, H x c → H y c →
      ∀ z, HereditarilyCountable z → z ∈ x → z ∈ y := by
  obtain ⟨I, -, h1, h2⟩ := h
  obtain ⟨K, hK⟩ := exists_K
  refine ⟨HasCode I K, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, n, φ, p, i, a, hp, ha, hi, hz⟩ := h2 x hx
    exact ⟨⟨m, n, φ, fun k => K (p k).1⟩, p, i, a, hp, fun _ => rfl, ha, hi, hz⟩
  · rintro x hx y hy ⟨m, n, φ, q⟩ ⟨p, i, a, hp, hq, ha, hi, hz⟩ ⟨p', i', a', hp', hq', ha', hi', hz'⟩
      z hzc hzx
    have hpp : p = p' := by
      funext k
      exact Subtype.ext (hK _ _ (hp k) (hp' k) ((hq k).trans (hq' k).symm))
    subst hpp
    have hzL := lr_trans hx hzx
    refine (hz' ⟨z, hzL⟩).2 ?_
    refine (h1 _ _ φ (Fin.cons ⟨z, hzL⟩ p) i i' a a' ?_ ha hi ha' hi').1 ((hz ⟨z, hzL⟩).1 hzx)
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hzc
    · exact hp k

theorem part2 (h : SharpOfReals) (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}, (∀ a, f a < ω_ 1) ∧
      ∀ g ∈ LR, IsFun g → ∃ b, ∀ a ∈ Agree f g, a ≤ b := by
  obtain ⟨H, hH1, hH2⟩ := sharp_codes h
  have hcard : #(Set.Iio (ω_ 1 : Ordinal.{0})) = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
    rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
  have he : Nonempty (C ↪ Set.Iio (ω_ 1 : Ordinal.{0})) := by
    rw [← Cardinal.lift_mk_le', hcard, Cardinal.lift_lift]
    have := card_C
    rw [hCH] at this
    exact Cardinal.lift_le.2 this
  obtain ⟨e⟩ := he
  have hf : ∀ a : Set.Iio (ω_ 1 : Ordinal.{0}), ∃ o : Ordinal.{0}, o < ω_ 1 ∧
      ∀ c, e c ≤ a → ∀ g ∈ LR, IsFun g → H g c → ZFSet.pair a.1.toZFSet o.toZFSet ∉ g := by
    intro a
    by_contra hcon
    push Not at hcon
    have hT : {c | e c ≤ a}.Countable := by
      have h3 : (Set.Iio (Order.succ a.1)).Countable :=
        countable_Iio ((Cardinal.isSuccLimit_omega 1).succ_lt a.2)
      have h4 : ((fun c => (e c).1) ⁻¹' (Set.Iio (Order.succ a.1))).Countable :=
        h3.preimage_of_injOn (fun x _ y _ hxy => e.injective (Subtype.ext hxy))
      refine h4.mono fun c hc => ?_
      have hc' : (e c).1 ≤ a.1 := hc
      exact Order.lt_succ_iff.2 hc'
    have hB : (⋃ c ∈ {c | e c ≤ a}, {o : Ordinal.{0} | o < ω_ 1 ∧ ∃ g ∈ LR, IsFun g ∧ H g c ∧
        ZFSet.pair a.1.toZFSet o.toZFSet ∈ g}).Countable := by
      refine hT.biUnion fun c _ => Set.Subsingleton.countable ?_
      rintro o ⟨ho, g, hg, hgf, hgc, hog⟩ o' ⟨ho', g', hg', hgf', hgc', hog'⟩
      exact Ordinal.toZFSet_injective
        (hgf' _ _ _ (hH2 g hg g' hg' c hgc hgc' _ (hc_pair a.2 ho) hog) hog')
    have hU : (Set.Iio (ω_ 1 : Ordinal.{0})).Countable := by
      refine hB.mono fun o ho => ?_
      obtain ⟨c, hc, g, hg, hgf, hgc, hog⟩ := hcon o ho
      simp only [Set.mem_iUnion]
      exact ⟨c, hc, ho, g, hg, hgf, hgc, hog⟩
    rw [← Cardinal.le_aleph0_iff_set_countable, hcard, Cardinal.lift_le_aleph0] at hU
    exact absurd hU (not_le.2 Cardinal.aleph0_lt_aleph_one)
  choose f hf1 hf2 using hf
  refine ⟨f, hf1, fun g hg hgf => ?_⟩
  obtain ⟨c, hc⟩ := hH1 g hg
  refine ⟨e c, fun a ha => ?_⟩
  by_contra hlt
  exact hf2 a c (not_le.1 hlt).le g hg hgf hc ha

theorem club_Ici {α : Type*} [LinearOrder α] (x : α) : IsClub (Set.Ici x) := by
  refine ⟨?_, fun a => ⟨max x a, le_max_left _ _, le_max_right _ _⟩⟩
  intro d hd hne _ a ha
  obtain ⟨y, hy⟩ := hne
  exact le_trans (hd hy) (ha.1 hy)

theorem part1 (h : SharpOfReals) (hL : LRCovering) : (ℵ_ 2 : Cardinal.{0}) ≤ 𝔠 := by
  by_contra hlt
  rw [not_le] at hlt
  have h12 : (ℵ_ 2 : Cardinal.{0}) = Order.succ ℵ₁ := by
    rw [← Cardinal.aleph_succ, Order.succ_eq_add_one, one_add_one_eq_two]
  have hCH : (𝔠 : Cardinal.{0}) = ℵ₁ :=
    le_antisymm (Order.lt_succ_iff.1 (h12 ▸ hlt)) Cardinal.aleph_one_le_continuum
  obtain ⟨f, hf, hfg⟩ := part2 h hCH
  have h0 : (0 : Ordinal.{0}) < ω_ 1 := Ordinal.omega_pos 1
  haveI : Nonempty (Set.Iio (ω_ 1 : Ordinal.{0})) := ⟨⟨0, h0⟩⟩
  obtain ⟨g, hg, hgf, hst⟩ := hL Set.univ IsStationary.univ f
    (fun a _ => (hf a).trans (Ordinal.omega_lt_omega.2 (by norm_num)))
  obtain ⟨b, hb⟩ := hfg g hg hgf
  obtain ⟨a, ha, ha'⟩ := hst (club_Ici
    (⟨Order.succ b.1, (Cardinal.isSuccLimit_omega 1).succ_lt b.2⟩ : Set.Iio (ω_ 1 : Ordinal.{0})))
  have h3 : a.1 ≤ b.1 := hb a ha.2
  have h4 : Order.succ b.1 ≤ a.1 := ha'
  exact absurd (Order.succ_le_iff.1 h4) (not_lt.2 h3)

theorem diamond_CH (h : Diamond) : (𝔠 : Cardinal.{0}) ≤ ℵ₁ := by
  obtain ⟨A, hA⟩ := h
  have hw : (ω : Ordinal.{0}) < ω_ 1 := Ordinal.omega0_lt_omega_one
  have hn : ∀ n : ℕ, (n : Ordinal.{0}) < ω_ 1 := fun n => (Ordinal.nat_lt_omega0 n).trans hw
  have key : ∀ X : Set ℕ, ∃ a : Set.Iio (ω_ 1 : Ordinal.{0}), ∀ n : ℕ, n ∈ X ↔ ⟨n, hn n⟩ ∈ A a := by
    intro X
    obtain ⟨a, ha, ha'⟩ := hA {b | ∃ n ∈ X, b.1 = (n : Ordinal.{0})}
      (club_Ici (⟨ω, hw⟩ : Set.Iio (ω_ 1 : Ordinal.{0})))
    refine ⟨a, fun n => ?_⟩
    have h1 := Set.ext_iff.1 ha ⟨n, hn n⟩
    have h2 : (⟨n, hn n⟩ : Set.Iio (ω_ 1 : Ordinal.{0})) ∈ Set.Iio a := by
      have h3 : (ω : Ordinal.{0}) ≤ a.1 := ha'
      exact (Ordinal.nat_lt_omega0 n).trans_le h3
    simp only [Set.mem_inter_iff, h2, and_true] at h1
    rw [← h1]
    simp
  choose F hF using key
  have hinj : Function.Injective F := fun X Y hXY => by
    ext n
    rw [hF X, hF Y, hXY]
  have := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega, Cardinal.lift_lift] at this
  have h5 := Cardinal.lift_le.1 this
  simpa using h5

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_489366.main := by
  intro h
  refine ⟨OMA_Helpers.part1 h, OMA_Helpers.part2 h, fun hD hL => ?_⟩
  have h1 := (OMA_Helpers.part1 h hL).trans (OMA_Helpers.diamond_CH hD)
  exact absurd h1 (not_le.2 (Cardinal.aleph_lt_aleph.2 (by norm_num)))
