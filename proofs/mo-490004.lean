import OMAStatements.S_mo_490004
import Mathlib

namespace OMA_Helpers
open Cardinal

lemma step {K : Type} [LinearOrder K] [WellFoundedLT K] (S T : Set K) (c : Cardinal.{0})
    (g : K → K → K) (hT : Cardinal.mk T ≤ c)
    (h : ∀ b ∈ S, ∀ x ∈ S, x < b → g b x ∈ T)
    (inj : ∀ b ∈ S, ∀ x y, x < b → y < b → g b x = g b y → x = y) :
    Cardinal.mk S ≤ Order.succ c := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (Order.succ c).ord < Ordinal.type (fun x y : S => x < y) :=
    (Cardinal.ord_lt_ord.2 hc).trans_le (Cardinal.ord_le_type (fun x y : S => x < y))
  obtain ⟨b, hb⟩ := Ordinal.typein_surj (fun x y : S => x < y) h1
  have h2 : Cardinal.mk {x : S // x < b} = Order.succ c := by
    have := congrArg Ordinal.card hb
    rw [Cardinal.card_ord] at this
    rw [← this]
    rfl
  have h3 : Cardinal.mk {x : S // x < b} ≤ Cardinal.mk T := by
    refine Cardinal.mk_le_of_injective
      (f := fun x => (⟨g b.1 x.1.1, h _ b.2 _ x.1.2 x.2⟩ : T)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.ext (inj _ b.2 _ _ x.2 y.2 (congrArg Subtype.val hxy)))
  rw [h2] at h3
  exact absurd (Order.lt_succ c) (not_lt.mpr (h3.trans hT))

lemma emb {K : Type} [LinearOrder K] (S T : Set K) 
    (h : ∀ b ∈ S, Cardinal.mk (Set.Iio b) ≤ Cardinal.mk T) :
    ∃ g : K → K → K, (∀ b ∈ S, ∀ x, x < b → g b x ∈ T) ∧
      (∀ b ∈ S, ∀ x y, x < b → y < b → g b x = g b y → x = y) := by
  classical
  have h' : ∀ b : K, ∃ g : K → K, b ∈ S → (∀ x, x < b → g x ∈ T) ∧
      (∀ x y, x < b → y < b → g x = g y → x = y) := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (h b hb)
      refine ⟨fun x => if hx : x < b then (e ⟨x, hx⟩).1 else x, fun _ => ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [hx, dif_pos]
        exact (e ⟨x, hx⟩).2
      · intro x y hx hy hxy
        simp only [hx, hy, dif_pos] at hxy
        exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    · exact ⟨id, fun h => absurd h hb⟩
  choose g hg using h'
  exact ⟨g, fun b hb => (hg b hb).1, fun b hb => (hg b hb).2⟩

def ar (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 => a n

def fn {K : Type} (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K) (g e : K → K → K) :
    ∀ i, (Fin (ar a i) → K) → K
  | 0 => fun v => g (v (0 : Fin 2)) (v (1 : Fin 2))
  | 1 => fun v => e (v (0 : Fin 2)) (v (1 : Fin 2))
  | n + 2 => f n

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_490004.main := by
  classical
  intro K _ _ M0 M1 μ ν hK hM1 hM0 hμ hsub hI1 hI0 hC
  have key : ∀ (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K), ∃ X : Set K,
      OMA.S_mo_490004.Closed a f X ∧
        Cardinal.mk X = Order.succ (Order.succ ν) ∧
        Cardinal.mk (X ∩ M1 : Set K) = Order.succ ν ∧
        Cardinal.mk (X ∩ M0 : Set K) = ν := by
    intro a f
    obtain ⟨g, hg, hg'⟩ := emb (Set.univ : Set K) M1 (fun b _ => by rw [hM1]; exact hI1 b)
    obtain ⟨e, he, he'⟩ := emb M1 M0 (fun b hb => by rw [hM0]; exact hI0 b hb)
    obtain ⟨X, hX, hX2, hX0⟩ := hC (ar a) (fn a f g e)
    have cg : ∀ b ∈ X, ∀ x ∈ X, g b x ∈ X := fun b hb x hx =>
      hX 0 (![b, x] : Fin 2 → K) (fun j : Fin 2 => by fin_cases j <;> simpa)
    have ce : ∀ b ∈ X, ∀ x ∈ X, e b x ∈ X := fun b hb x hx =>
      hX 1 (![b, x] : Fin 2 → K) (fun j : Fin 2 => by fin_cases j <;> simpa)
    refine ⟨X, fun i v hv => hX (i + 2) v hv, hX2, le_antisymm ?_ ?_, hX0⟩
    · exact step (X ∩ M1) (X ∩ M0) ν e hX0.le
        (fun b hb x hx hxb => ⟨ce b hb.1 x hx.1, he b hb.2 x hxb⟩)
        (fun b hb => he' b hb.2)
    · by_contra hc
      rw [not_le, Order.lt_succ_iff] at hc
      have := step X (X ∩ M1) ν g hc
        (fun b hb x hx hxb => ⟨cg b hb x hx, hg b trivial x hxb⟩)
        (fun b _ => hg' b trivial)
      rw [hX2] at this
      exact absurd (Order.lt_succ (Order.succ ν)) (not_lt.mpr this)
  refine ⟨key, ?_, ?_⟩
  · intro a f
    obtain ⟨X, h1, h2, h3, _⟩ := key a f
    exact ⟨X, h1, h2, h3⟩
  · intro a f
    have hne : Nonempty M1 := by
      rw [← Cardinal.mk_ne_zero_iff, hM1]
      exact ((zero_le (a := μ)).trans_lt (Order.lt_succ μ)).ne'
    obtain ⟨d⟩ := hne
    obtain ⟨X, h1, h2, h3, h4⟩ := key a (fun i v =>
      if h : ∀ j, v j ∈ M1 then (f i (fun j => ⟨v j, h j⟩)).1 else d.1)
    refine ⟨{x : M1 | x.1 ∈ X}, ?_, ?_, ?_⟩
    · intro i v hv
      have := h1 i (fun j => (v j).1) hv
      have h : ∀ j, (v j).1 ∈ M1 := fun j => (v j).2
      simpa [h] using this
    · rw [← h3]
      exact Cardinal.mk_congr
        ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
    · rw [← h4]
      exact Cardinal.mk_congr
        ⟨fun x => ⟨x.1.1, x.2.1, x.2.2⟩, fun x => ⟨⟨x.1, hsub x.2.2⟩, x.2.1, x.2.2⟩,
          fun _ => rfl, fun _ => rfl⟩
