import OMAStatements.S_mo_79565
import Mathlib

namespace OMA_H_S
open OMA.S_mo_79565 Cardinal

def bset (α : Type) (hinf : Infinite α) (S : SmallSupportSet α) (c : Cardinal.{0}) : SmallSupportSet α where
  carrier := S.carrier × {D : Set α // #D = c ∧ #D < #α}
  action :=
    letI := S.action
    { smul := fun g x => (g • x.1, ⟨g '' x.2.1, by
        rw [mk_image_eq g.injective]; exact x.2.2⟩)
      one_smul := fun x => by
        refine Prod.ext (one_smul _ x.1) (Subtype.ext ?_)
        change (fun a => (1 : Equiv.Perm α) a) '' x.2.1 = x.2.1
        simp
      mul_smul := fun g h x => by
        refine Prod.ext (mul_smul g h x.1) (Subtype.ext ?_)
        change (g * h : Equiv.Perm α) '' x.2.1 = g '' (h '' x.2.1)
        rw [Set.image_image]; rfl }
  supported := fun x => by
    obtain ⟨E, hE, h⟩ := S.supported x.1
    refine ⟨E ∪ x.2.1, ?_, fun g hg => ?_⟩
    · exact lt_of_le_of_lt (mk_union_le _ _)
        (add_lt_of_lt (aleph0_le_mk α) hE x.2.2.2)
    · refine Prod.ext (h g (fun a ha => hg a (Or.inl ha))) (Subtype.ext ?_)
      change g '' x.2.1 = x.2.1
      rw [Set.image_congr (g := id) (fun a ha => hg a (Or.inr ha)), Set.image_id]

def ocov (α : Type) [Nonempty α] (E : Set α) (hE : #E < #α) : Cover α (unitSet α) where
  domain :=
    { carrier := Equiv.Perm α ⧸ fixingSubgroup (Equiv.Perm α) E
      action := inferInstance
      supported := fun x => by
        induction x using QuotientGroup.induction_on with
        | H k =>
          refine ⟨k '' E, lt_of_le_of_lt mk_image_le hE, fun g hg => ?_⟩
          change ((g * k : Equiv.Perm α) : Equiv.Perm α ⧸ fixingSubgroup (Equiv.Perm α) E) = k
          rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
          intro a ha
          have h1 : g (k a) = k a := hg _ ⟨a, ha, rfl⟩
          have h2 : g⁻¹ (k a) = k a := by
            conv_lhs => rw [← h1]
            simp
          change (g * k)⁻¹ (k a) = a
          rw [mul_inv_rev, Equiv.Perm.mul_apply, h2]
          simp }
  proj := fun _ => PUnit.unit
  equivariant := fun _ _ => rfl
  surjective := fun _ => ⟨((1 : Equiv.Perm α) : Equiv.Perm α ⧸ fixingSubgroup (Equiv.Perm α) E), rfl⟩

lemma ocov_wisc (α : Type) [Nonempty α] (B : Cover α (unitSet α)) :
    ∃ (E : Set α) (hE : #E < #α), ∃ s : (ocov α E hE).domain.carrier → B.domain.carrier,
      EquivariantMap (ocov α E hE).domain B.domain s ∧ ∀ x, B.proj (s x) = (ocov α E hE).proj x := by
  obtain ⟨b, _⟩ := B.surjective PUnit.unit
  obtain ⟨E, hE, h⟩ := B.domain.supported b
  letI := B.domain.action
  have wd : ∀ x y : Equiv.Perm α, (QuotientGroup.leftRel (fixingSubgroup (Equiv.Perm α) E)) x y →
      x • b = y • b := by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply, mem_fixingSubgroup_iff] at hxy
    have : (x⁻¹ * y) • b = b := h _ (fun a ha => hxy a ha)
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm
  refine ⟨E, hE, Quotient.lift (fun g : Equiv.Perm α => g • b) wd, ?_, fun _ => rfl⟩
  intro g x
  induction x using QuotientGroup.induction_on with
  | H k =>
    change (g * k) • b = g • (k • b)
    exact mul_smul g k b

end OMA_H_S

open OMA.S_mo_79565 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_79565.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro α ⟨hinf, hreg, hsl⟩ S ⟨s0⟩ I C hI hW
    have ha : ∀ i, ∃ a, (C i).proj a = s0 := fun i => (C i).surjective s0
    choose a ha using ha
    have hs := fun i => (C i).domain.supported (a i)
    choose F hF hfix using hs
    set E := ⋃ i, F i with hEdef
    have hE : #E < #α := hreg I F hI hF
    have hP : #(Set E) < #α := hsl E hE
    obtain ⟨D0, hD0⟩ := le_mk_iff_exists_set.mp hP.le
    let B : Cover α S :=
      { domain := OMA_H_S.bset α hinf S (#(Set E))
        proj := fun x => x.1
        equivariant := fun _ _ => rfl
        surjective := fun t => ⟨(t, ⟨D0, hD0, hD0 ▸ hP⟩), rfl⟩ }
    obtain ⟨i, s, hs, _⟩ := hW B
    have key : ∀ g : Equiv.Perm α, (∀ x ∈ E, g x = x) → g '' (s (a i)).2.1 = (s (a i)).2.1 := by
      intro g hg
      have h1 := hs g (a i)
      rw [hfix i g (fun x hx => hg x (Set.mem_iUnion.mpr ⟨i, hx⟩))] at h1
      exact (congrArg (fun y : S.carrier × {D : Set α // #D = #(Set E) ∧ #D < #α} => y.2.1) h1).symm
    obtain ⟨hDc, hDl⟩ := (s (a i)).2.2
    revert key hDc hDl
    generalize (s (a i)).2.1 = D
    intro key hDc hDl
    have h1 : ¬ D ⊆ E := fun h => by
      have := mk_le_mk_of_subset h
      rw [hDc, mk_set] at this
      exact absurd this (not_le.mpr (cantor _))
    obtain ⟨x, hxD, hxE⟩ := Set.not_subset.mp h1
    have h2 : ∃ z, z ∉ D ∪ E := by
      by_contra h
      push Not at h
      have huniv : D ∪ E = Set.univ := Set.eq_univ_of_forall h
      have : #(D ∪ E : Set α) < #α :=
        lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt (aleph0_le_mk α) hDl hE)
      rw [huniv, mk_univ] at this
      exact lt_irrefl _ this
    obtain ⟨z, hz⟩ := h2
    rw [Set.mem_union, not_or] at hz
    classical
    have hg := key (Equiv.swap x z) (fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hxE (h ▸ hw)) (fun h => hz.2 (h ▸ hw)))
    apply hz.1
    rw [← hg]
    exact ⟨x, hxD, Equiv.swap_apply_left x z⟩
  · intro α _
    refine ⟨fun E => OMA_H_S.ocov α E.1 E.2, fun B => ?_⟩
    obtain ⟨E, hE, h⟩ := OMA_H_S.ocov_wisc α B
    exact ⟨⟨E, hE⟩, h⟩
  · refine ⟨inferInstance, ?_, ?_⟩
    · intro I E hI hE
      rw [mk_nat, lt_aleph0_iff_finite] at hI
      rw [mk_nat, lt_aleph0_iff_set_finite]
      exact Set.finite_iUnion (fun i => by
        have := hE i
        rwa [mk_nat, lt_aleph0_iff_set_finite] at this)
    · intro S hS
      rw [mk_nat, lt_aleph0_iff_set_finite] at hS
      rw [mk_nat, lt_aleph0_iff_finite]
      have := hS.to_subtype
      infer_instance
  · have hF : ∀ F : Finset ℕ, #(F : Set ℕ) < #ℕ := fun F => by
      rw [mk_nat, lt_aleph0_iff_set_finite]; exact F.finite_toSet
    refine ⟨fun F => OMA_H_S.ocov ℕ F (hF F), fun B => ?_⟩
    obtain ⟨E, hE, h⟩ := OMA_H_S.ocov_wisc ℕ B
    rw [mk_nat, lt_aleph0_iff_set_finite] at hE
    obtain ⟨F, rfl⟩ := hE.exists_finset_coe
    exact ⟨F, h⟩
