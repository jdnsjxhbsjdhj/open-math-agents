import OMAReductions.R_Erdos597_erdos_597_variants_finite_R2
import Mathlib.SetTheory.Cardinal.Ordinal

/-! A finite matching embeds in the blue graph if blue edges survive every finite
vertex deletion. Otherwise a tail beyond a finite blue vertex cover is red. -/

-- Credit: @bigdegenenergy.

open Ordinal
open scoped Ordinal

namespace OMA.Matching597

private theorem embedMatching {W V : Type} [Fintype W] (G : SimpleGraph W)
    (B : SimpleGraph V) (hG : ∀ a b c, G.Adj a b → G.Adj a c → b = c)
    (fresh : ∀ s : Finset V, ∃ x y, x ∉ s ∧ y ∉ s ∧ B.Adj x y) :
    ∃ f : W → V, Function.Injective f ∧ ∀ a b, G.Adj a b → B.Adj (f a) (f b) := by
  classical
  obtain ⟨v, _, _, _, _⟩ := fresh ∅
  have aux (s : Finset W) : ∃ f : W → V, Set.InjOn f (↑s : Set W) ∧
      ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → B.Adj (f a) (f b) := by
    induction s using Finset.strongInductionOn
    next s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨fun _ => v, by simp, by simp⟩
      let t := s.filter (fun w => w ≠ a ∧ ¬G.Adj a w)
      have mt (w : W) : w ∈ t ↔ w ∈ s ∧ w ≠ a ∧ ¬G.Adj a w := Finset.mem_filter
      have ht : t ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro e
        exact (mt a |>.mp (e.symm ▸ ha)).2.1 rfl
      obtain ⟨f, hf, he⟩ := ih t ht
      obtain ⟨x, y, hx, hy, hxy⟩ := fresh (t.image f)
      have avoid (w : W) (hw : w ∈ t) : x ≠ f w ∧ y ≠ f w :=
        ⟨fun h => hx (h.symm ▸ Finset.mem_image_of_mem f hw),
          fun h => hy (h.symm ▸ Finset.mem_image_of_mem f hw)⟩
      let g (w : W) := if w = a then x else if G.Adj a w then y else f w
      refine ⟨g, ?_, ?_⟩
      · intro b hb c hc hbc
        change b ∈ s at hb
        change c ∈ s at hc
        have ne := hxy.ne
        have hinj : ∀ b ∈ t, ∀ c ∈ t, f b = f c → b = c := fun _ hb _ hc => hf hb hc
        dsimp only [g] at hbc
        by_cases hba : b = a <;> by_cases hca : c = a <;>
          by_cases hab : G.Adj a b <;> by_cases hac : G.Adj a c <;>
          simp only [hba, hca, hab, hac, if_true, if_false] at hbc <;> grind
      · intro b hb c hc hbc
        change B.Adj (if b = a then x else if G.Adj a b then y else f b)
          (if c = a then x else if G.Adj a c then y else f c)
        have hcb := hbc.symm
        have hne := hbc.ne
        have hyx := hxy.symm
        by_cases hba : b = a <;> by_cases hca : c = a <;>
          by_cases hab : G.Adj a b <;> by_cases hac : G.Adj a c <;>
          simp only [hba, hca, hab, hac, if_true, if_false] <;>
          grind [SimpleGraph.Adj.symm]
  obtain ⟨f, hf, he⟩ := aux Finset.univ
  exact ⟨f, fun _ _ => hf (Finset.mem_univ _) (Finset.mem_univ _),
    fun a b => he a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

private theorem redTail
    (red blue : SimpleGraph (((ω_ 1) ^ (2 : ℕ) : Ordinal.{0}).ToType))
    (h : IsCompl red blue) (s : Finset (((ω_ 1) ^ (2 : ℕ) : Ordinal.{0}).ToType))
    (hs : ∀ a b, a ∉ s → b ∉ s → ¬blue.Adj a b) :
    ∃ S, red.IsClique S ∧ typeLT S = (ω_ 1) * ω := by
  classical
  let α : Ordinal.{0} := (ω_ 1) ^ (2 : ℕ)
  let β : Ordinal.{0} := (ω_ 1) * ω
  let o : Ordinal.{0} := ω_ 1
  have ho : 0 < o := omega_pos 1
  have hω : ω < o := omega0_lt_omega_one
  let r (v : α.ToType) : Ordinal.{0} := (ToType.mk.symm v : Set.Iio α).val
  have hα : α = o * o := pow_two o
  have hb : ∃ δ < o, ∀ v ∈ s, r v < o * δ := by
    clear hs
    have hv (v : α.ToType) : ∃ δ < o, r v < o * δ := by
      apply (lt_mul_iff_of_isSuccLimit (c := o) (Cardinal.isSuccLimit_omega 1)).mp
      rw [← hα]
      exact (ToType.mk.symm v : Set.Iio α).property
    induction s using Finset.induction_on with
    | empty => exact ⟨0, ho, by simp⟩
    | @insert v s hvs ih =>
      obtain ⟨δ, hδ, hδs⟩ := ih
      obtain ⟨ε, hε, hεv⟩ := hv v
      refine ⟨max δ ε, max_lt hδ hε, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hεv.trans_le ((isNormal_mul_right ho).strictMono.monotone (le_max_right δ ε))
      · exact (hδs w hw).trans_le
          ((isNormal_mul_right ho).strictMono.monotone (le_max_left δ ε))
  obtain ⟨δ, hδ, hδs⟩ := hb
  have hbound : o * δ + β < α := by
    rw [hα, show β = o * ω from rfl, ← mul_add]
    exact mul_lt_mul_of_pos_left (isPrincipal_add_omega 1 hδ hω) ho
  let q (u : β.ToType) : Set.Iio β := ToType.mk.symm u
  let f (u : β.ToType) : α.ToType := ToType.mk ⟨o * δ + (q u).val,
    (((add_lt_add_iff_left (o * δ)).2 (q u).property).trans hbound)⟩
  have hm : StrictMono f := by
    intro u v huv
    apply ToType.mk.strictMono
    exact (add_lt_add_iff_left (o * δ)).2 (ToType.mk.symm.strictMono huv)
  let e := OrderEmbedding.ofStrictMono f hm
  have hf (u : β.ToType) : f u ∉ s := by
    intro hu
    have hh := hδs (f u) hu
    have hval : r (f u) = o * δ + (q u).val := by simp [r, f]
    rw [hval] at hh
    exact (not_lt_of_ge (le_self_add)) hh
  refine ⟨Set.range e, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
    have hred : red = blueᶜ := h.eq_compl
    rw [hred, SimpleGraph.compl_adj]
    exact ⟨huv, hs _ _ (hf u) (hf v)⟩
  · exact OrderEmbedding.orderIso (f := e) |>.toRelIsoLT |>.symm |>.ordinalType_congr |>.trans (type_toType β)

end OMA.Matching597

open OMA.Matching597

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_finite_R2.H1 := by
  classical
  intro W inst G hG red blue h
  by_cases hf : ∀ s : Finset _, ∃ x y, x ∉ s ∧ y ∉ s ∧ blue.Adj x y
  · exact Or.inr (embedMatching G blue hG hf)
  · push Not at hf
    obtain ⟨s, hs⟩ := hf
    exact Or.inl (redTail red blue h s hs)
