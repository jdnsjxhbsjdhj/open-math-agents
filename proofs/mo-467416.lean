import OMAStatements.S_mo_467416
import Mathlib

namespace OMA_Helpers
open ZFSet OMA.S_mo_467416
universe u

theorem mem_df {x y a : ZFSet.{u}} : a ∈ x \ y ↔ a ∈ x ∧ a ∉ y := by simp

theorem mem_dom {x a : ZFSet.{u}} : a ∈ dom x ↔ ∃ b, ZFSet.pair a b ∈ x := by
  unfold dom
  rw [ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨b, hb⟩ := h
  rw [ZFSet.mem_sUnion]
  refine ⟨{a}, ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨_, hb, by simp [ZFSet.pair]⟩

theorem od_dom {x : ZFSet.{u}} (h : OD x) : OD (dom x) := OD.dom h fun _ => mem_dom

theorem od_empty : OD (∅ : ZFSet.{u}) := by
  have := OD.level (0 : Ordinal.{u})
  simpa using this

theorem od_fin (S : Set ZFSet.{u}) (hS : S.Finite) :
    (∀ x ∈ S, OD x) → ∃ z, OD z ∧ ∀ w, w ∈ z ↔ w ∈ S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨∅, od_empty, by simp⟩
  | @insert a S _ _ ih =>
    intro h
    obtain ⟨z, hz, hm⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    have ha := h a (Set.mem_insert _ _)
    refine ⟨_, OD.union (OD.pair (OD.pair ha ha) hz), fun w => ?_⟩
    simp [hm]

theorem fin_level (n : ℕ) : {x : ZFSet.{u} | x ∈ vonNeumann (n : Ordinal.{u})}.Finite ∧
    ∀ x ∈ vonNeumann (n : Ordinal.{u}), OD x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : vonNeumann ((n + 1 : ℕ) : Ordinal.{u}) = powerset (vonNeumann (n : Ordinal.{u})) := by
      rw [← vonNeumann_succ]; simp
    rw [e]
    constructor
    · refine Set.Finite.of_finite_image (f := fun x : ZFSet.{u} => {y | y ∈ x})
        (ih.1.finite_subsets.subset ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩ y hy
        exact (ZFSet.mem_powerset.1 hx) hy
      · intro x _ y _ h
        ext z
        exact Set.ext_iff.1 h z
    · intro x hx
      have hx := ZFSet.mem_powerset.1 hx
      obtain ⟨z, hz, hm⟩ := od_fin {y | y ∈ x} (ih.1.subset fun y hy => hx hy)
        fun y hy => ih.2 y (hx hy)
      have : z = x := by ext w; exact hm w
      exact this ▸ hz

theorem od_omega {a : ZFSet.{u}} (h : a ∈ vonNeumann Ordinal.omega0.{u}) : OD a := by
  rw [mem_vonNeumann] at h
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 h
  refine (fin_level (n + 1)).2 a ?_
  rw [mem_vonNeumann, hn]
  exact_mod_cast Nat.lt_succ_self n

theorem od_mem {X a : ZFSet.{u}} (hX : OD X) (ha : OD a) :
    ∃ A, OD A ∧ ∀ y, y ∈ A ↔ y ∈ X ∧ a ∈ y := by
  let E : ZFSet.{u} := (ZFSet.prod {a, a} X).sep fun w => ∃ u v, w = ZFSet.pair u v ∧ u ∈ v
  have hE : OD E := by
    refine OD.eps (OD.pair ha ha) hX fun w => ?_
    simp only [E, ZFSet.mem_sep, ZFSet.mem_prod]
    constructor
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, u', v', h, h'⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h
      exact ⟨_, hu, _, hv, rfl, h'⟩
    · rintro ⟨u, hu, v, hv, rfl, h⟩
      exact ⟨⟨u, hu, v, hv, rfl⟩, u, v, rfl, h⟩
  have mE : ∀ u v, ZFSet.pair u v ∈ E ↔ u = a ∧ v ∈ X ∧ u ∈ v := by
    intro u v
    simp only [E, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hu, hv⟩, u', v', h, h'⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h
      exact ⟨by simpa using hu, hv, h'⟩
    · rintro ⟨rfl, hv, h⟩
      exact ⟨⟨by simp, hv⟩, _, _, rfl, h⟩
  let W : ZFSet.{u} := (ZFSet.prod X {a, a}).sep fun w => ∃ u v, w = ZFSet.pair u v ∧ ZFSet.pair v u ∈ E
  have hW : OD W := by
    refine OD.swap hE fun w => ?_
    simp only [W, ZFSet.mem_sep]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨u, v, rfl, h⟩ := h
    obtain ⟨rfl, h1, h2⟩ := (mE _ _).1 h
    simp [h1]
  refine ⟨dom W, od_dom hW, fun y => ?_⟩
  rw [mem_dom]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨u, v, h, h'⟩ := (ZFSet.mem_sep.1 hb).2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h
    obtain ⟨rfl, h1, h2⟩ := (mE _ _).1 h'
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, ZFSet.mem_sep.2 ⟨by simp [h1], y, a, rfl, (mE _ _).2 ⟨rfl, h1, h2⟩⟩⟩

theorem generic {X : ZFSet.{u}} (hX : OD X) {x} (hx : x ∈ X) : IsGeneric X (G X x) := by
  refine ⟨fun A h => h.1, ⟨⟨hX, fun _ h => h, ⟨x, hx⟩⟩, hx⟩, fun A hA B hB h => ⟨hB, h hA.2⟩,
    fun A hA B hB => ?_, fun A hA => ?_, fun D hD => ?_⟩
  · have h : x ∈ A ∩ B := ZFSet.mem_inter.2 ⟨hA.2, hB.2⟩
    exact ⟨⟨OD.inter hA.1.1 hB.1.1, fun _ h => hA.1.2.1 (ZFSet.mem_inter.1 h).1, ⟨x, h⟩⟩, h⟩
  · by_cases h : x ∈ A
    · exact Or.inl ⟨hA, h⟩
    · have h : x ∈ X \ A := mem_df.2 ⟨hx, h⟩
      exact Or.inr ⟨⟨OD.diff hX hA.1, fun _ h => (mem_df.1 h).1, ⟨x, h⟩⟩, h⟩
  · by_contra hc
    have h : x ∈ X \ (⋃₀ D : ZFSet) := by
      refine mem_df.2 ⟨hx, fun h => hc ?_⟩
      obtain ⟨A, hA, h⟩ := ZFSet.mem_sUnion.1 h
      exact ⟨A, hA, hD.2.1 A hA, h⟩
    obtain ⟨B, hB, hs⟩ := hD.2.2 _ ⟨OD.diff hX (OD.union hD.1),
      fun _ h => (mem_df.1 h).1, ⟨x, h⟩⟩
    obtain ⟨y, hy⟩ := (hD.2.1 B hB).2.2
    exact (mem_df.1 (hs hy)).2 (ZFSet.mem_sUnion.2 ⟨B, hB, hy⟩)

theorem cond_dom {X Y P : ZFSet.{u}} (hP : Cond (ZFSet.prod X Y) P) : Cond X (dom P) := by
  refine ⟨od_dom hP.1, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := mem_dom.1 ha
    exact (ZFSet.pair_mem_prod.1 (hP.2.1 hb)).1
  · obtain ⟨w, hw⟩ := hP.2.2
    obtain ⟨a, _, b, _, rfl⟩ := ZFSet.mem_prod.1 (hP.2.1 hw)
    exact ⟨a, mem_dom.2 ⟨b, hw⟩⟩

theorem proj {X Y P q : ZFSet.{u}} (hY : OD Y) (hP : Cond (ZFSet.prod X Y) P)
    (hq : Cond X q) (h : q ⊆ dom P) : ∃ R, Cond (ZFSet.prod X Y) R ∧ R ⊆ P ∧ dom R = q := by
  have e : dom (P ∩ ZFSet.prod q Y) = q := by
    ext a
    simp only [mem_dom, ZFSet.mem_inter, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨b, h⟩ => h.2.1, fun ha => ?_⟩
    obtain ⟨b, hb⟩ := mem_dom.1 (h ha)
    exact ⟨b, hb, ha, (ZFSet.pair_mem_prod.1 (hP.2.1 hb)).2⟩
  refine ⟨P ∩ ZFSet.prod q Y, ⟨OD.inter hP.1 (OD.prod hq.1 hY),
    fun _ h => hP.2.1 (ZFSet.mem_inter.1 h).1, ?_⟩, fun _ h => (ZFSet.mem_inter.1 h).1, e⟩
  obtain ⟨a, ha⟩ := hq.2.2
  obtain ⟨b, hb⟩ := mem_dom.1 (e.symm ▸ ha : a ∈ dom (P ∩ ZFSet.prod q Y))
  exact ⟨_, hb⟩

theorem image {X Y x y : ZFSet.{u}} (hY : OD Y) (hy : y ∈ Y) :
    dom '' G (ZFSet.prod X Y) (ZFSet.pair x y) = G X x := by
  ext q
  constructor
  · rintro ⟨P, ⟨hP, h⟩, rfl⟩
    exact ⟨cond_dom hP, mem_dom.2 ⟨y, h⟩⟩
  · rintro ⟨hq, h⟩
    have h' : ZFSet.pair x y ∈ ZFSet.prod q Y := ZFSet.pair_mem_prod.2 ⟨h, hy⟩
    refine ⟨ZFSet.prod q Y, ⟨⟨OD.prod hq.1 hY, fun w hw => ?_, ⟨_, h'⟩⟩, h'⟩, ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hw
      exact ZFSet.pair_mem_prod.2 ⟨hq.2.1 ha, hb⟩
    · ext a
      simp only [mem_dom, ZFSet.pair_mem_prod]
      exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨y, h, hy⟩⟩

theorem od_Rl : OD Rl.{u} := by
  have := OD.level (Order.succ Ordinal.omega0.{u})
  rwa [vonNeumann_succ] at this

theorem od_pow (n : ℕ) : OD (RlPow.{u} n) := by
  induction n with
  | zero =>
    have := OD.pair od_empty.{u} od_empty
    simpa [RlPow] using this
  | succ n ih => exact OD.prod ih od_Rl

theorem tup_mem (s : ℕ → ZFSet.{u}) (hs : ∀ n, s n ∈ Rl) (n : ℕ) : tup s n ∈ RlPow n := by
  induction n with
  | zero => simp [tup, RlPow]
  | succ n ih => exact ZFSet.pair_mem_prod.2 ⟨ih, hs n⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_467416 in
theorem OMA.solution : type_of% @OMA.S_mo_467416.main := by
  refine ⟨fun X hX => ⟨fun x hx => generic hX hx, fun A hA => ?_⟩, fun X hX hR x hx a => ?_,
    fun X Y hX hY => ⟨fun P hP => ⟨cond_dom hP, fun q hq h => proj hY hP hq h⟩,
      fun x _ y hy => image hY hy⟩, od_pow,
    fun s hs n => ⟨generic (od_pow n) (tup_mem s hs n), image od_Rl (hs n)⟩, fun n P t hP ht => ?_⟩
  · obtain ⟨x, hx⟩ := hA.2.2
    exact ⟨x, hA.2.1 hx, hA, hx⟩
  · constructor
    · intro ha
      have haV := ZFSet.mem_powerset.1 (hR hx) ha
      obtain ⟨A, hA, hm⟩ := od_mem hX (od_omega haV)
      have h := (hm x).2 ⟨hx, ha⟩
      exact ⟨haV, A, ⟨⟨hA, fun y hy => ((hm y).1 hy).1, ⟨x, h⟩⟩, h⟩, fun y hy => ((hm y).1 hy).2⟩
    · rintro ⟨_, A, hA, h⟩
      exact h x hA.2
  · obtain ⟨y, hy⟩ := mem_dom.1 ht
    exact ⟨y, (ZFSet.pair_mem_prod.1 (hP.2.1 hy)).2, hP, hy⟩
