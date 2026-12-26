import OMAStatements.S_mo_138602
import Mathlib

namespace OMA_H_C
open OMA.S_mo_138602.MO138602 Filter Topology
variable {X G : Type} [TopologicalSpace X] [Group G]

def condition (D : Data X G) (x : X) (s : X → G) :=
  ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x

theorem chart (D : Data X G) (i x) (h : x ∈ D.U i) (s : X → G) :
    condition D x s ↔ ∀ᶠ y in 𝓝 x, D.c i y y * s y = D.c i x x * s x :=
  eventually_congr <| by
    filter_upwards [(D.opened i).mem_nhds h, (D.opened x).mem_nhds (D.center x),
      D.lc i x x h (D.center x)] with y hi hx hc
    rw [← D.coc i x y y hi hx (D.center y), hc, mul_assoc, mul_right_inj]

theorem cs (D : Data X G) (i x) (h : x ∈ D.U i) : condition D x fun y => D.c y i y := by
  filter_upwards [D.lc x i x (D.center x) h, (D.opened x).mem_nhds (D.center x),
    (D.opened i).mem_nhds h] with y h1 h2 h3
  rw [D.coc x y i y h2 (D.center y) h3, h1]

theorem value (P : Bundle X G) (x y g) : ∃ s, P.sec x s ∧ s y = g :=
  let ⟨s, hs⟩ := P.exists_sec x
  ⟨_, P.translate x s hs ((s y)⁻¹ * g), by simp⟩

theorem compareSec (P : Bundle X G) {x u} (hu : P.sec x u) (s : X → G) :
    P.sec x s ↔ ∀ᶠ y in 𝓝 x, (u y)⁻¹ * s y = (u x)⁻¹ * s x :=
  have ht := P.translate x u hu ((u x)⁻¹ * s x)
  ⟨fun hs => (P.unique x _ _ ht hs (by simp)).mono fun y h => by simp [← h],
    fun hs => P.congr_sec x _ _ ht (hs.mono fun y h => by simp [← h])⟩

theorem presentation : Presentation X G := by
  refine ⟨fun D => ⟨⟨condition D, fun x => ⟨_, cs D x x (D.center x)⟩,
    fun x s hs => (hs.eventually_nhds.and (hs.and ((D.opened x).mem_nhds (D.center x)))).mono
      fun y ⟨hy, hv, hm⟩ => (chart D x y hm s).2 (hv ▸ hy),
    fun x s t hs h => (hs.and h).mono fun y ⟨hy, hh⟩ => h.self_of_nhds ▸ hh ▸ hy,
    fun x s hs g => hs.mono fun y hy => by simp [← mul_assoc, hy],
    fun x s t hs ht h => (hs.and ht).mono fun y ⟨hy, hz⟩ =>
      mul_left_cancel (hy.trans (h.trans hz.symm))⟩, fun _ _ => Iff.rfl⟩,
    fun P => ?_, fun D E P Q hP hQ a => ⟨fun h x s => ?_, fun h i j x hi hj => ?_⟩,
    fun Y _ f D P Q hP hQ x t => ?_,
    fun Y _ f D E a h i j x hi hj => (f.continuousAt x).eventually (h _ _ _ hi hj)⟩
  · choose u hu hv using fun x => value P x x 1
    exact ⟨⟨fun i => {x | P.sec x (u i)}, fun i => isOpen_iff_mem_nhds.2 fun x => P.local_sec x _,
      hu, fun i j x => (u i x)⁻¹ * u j x, fun i j x hi hj => (compareSec P hi _).1 hj,
      fun _ _ _ _ _ _ _ => by group⟩, fun x s => by simpa [hv] using compareSec P (hu x) s⟩
  · rw [compareSec P ((hP x _).2 (cs D x x (D.center x))), compareSec Q
      ((hQ x fun y => a y * D.c y x y).2 ((chart E x x (E.center x) _).2
        (by simpa only [mul_assoc] using h x x x (D.center x) (E.center x))))]
    simp [mul_assoc]
  · simpa only [mul_assoc] using
      (chart E j x hj _).1 ((hQ x _).1 ((h x _).1 ((hP x _).2 (cs D i x hi))))
  · have k s (hs : P.sec (f x) s) : Q.sec x (s ∘ f) :=
      (hQ x _).2 ((f.continuousAt x).eventually ((hP _ s).1 hs))
    exact ⟨fun ht => let ⟨s, hs, hv⟩ := value P (f x) (f x) (t x)
      ⟨s, hs, Q.unique x _ _ ht (k s hs) hv.symm⟩, fun ⟨s, hs, ht⟩ => Q.congr_sec x _ _ (k s hs) ht.symm⟩

theorem oneClass {z : X} (hz : ∀ x, 𝓝 z ≤ 𝓝 x) : OneClass X G := by
  refine ⟨⟨fun x s => ∀ᶠ y in 𝓝 x, s y = s x, fun _ => ⟨1, by simp⟩,
    fun x s h => h.eventually_nhds.mono fun y h' => h'.mono fun w hw => hw.trans h'.self_of_nhds.symm,
    fun x s t h h' => (h.and h').mono fun y ⟨h1, h2⟩ => h'.self_of_nhds ▸ h2 ▸ h1,
    fun x s h g => h.mono fun y h => by simp [h],
    fun x s t h h' e => (h.and h').mono fun y ⟨h1, h2⟩ => by rw [h1, h2, e]⟩,
    fun _ _ => Iff.rfl, fun P => ?_, fun a => ⟨fun h => ?_, by rintro ⟨g, rfl, -⟩ x s; simp⟩⟩
  · choose v hs hv using fun x => value P x z 1
    have hg x : P.sec x fun y => v y y := P.congr_sec x _ _ (hs x) ((P.local_sec x _ (hs x)).mono
      fun y h => by simpa [hv, eq_inv_mul_iff_mul_eq] using
        mem_of_mem_nhds (hz y ((compareSec P h _).1 (hs y))))
    exact ⟨fun y => v y y, fun x s => by rw [compareSec P (hg x)]; simp⟩
  · have hc x : a z = a x := by simpa using mem_of_mem_nhds (hz x ((h x 1).1 (by simp)))
    exact ⟨a z, funext fun x => (hc x).symm, fun _ h => h ▸ rfl⟩

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_138602.main := by
  exact fun _ _ _ _ _ => ⟨fun _ _ => OMA_H_C.presentation, OMA_H_C.oneClass genericPoint_specializes⟩
