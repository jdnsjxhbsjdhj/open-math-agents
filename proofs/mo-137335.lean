import OMAStatements.S_mo_137335
import Mathlib

namespace OMA_H_S
open OMA.S_mo_137335 OMA.S_mo_137335.CombMap

lemma kq {γ : Type*} (t : γ → γ → Prop) : Nonempty (Quotient (Relation.EqvGen.setoid t) ≃ Quot t) := by
  classical
  refine ⟨⟨Quotient.lift (Quot.mk t) (fun a b h => Quot.eqvGen_sound h),
    Quot.lift (Quotient.mk (Relation.EqvGen.setoid t))
      (fun a b h => Quotient.sound (Relation.EqvGen.rel _ _ h)), ?_, ?_⟩⟩
  · intro q; induction q using Quotient.inductionOn; rfl
  · intro q; induction q using Quot.inductionOn; rfl

lemma nc {α β : Type*} [Fintype α] [Fintype β] (r : α → α → Prop) (s : β → β → Prop)
    (f : α → β) (g : β → α)
    (hf : ∀ a b, r a b → Quot.mk s (f a) = Quot.mk s (f b))
    (hg : ∀ a b, s a b → Quot.mk r (g a) = Quot.mk r (g b))
    (h1 : ∀ a, Quot.mk r (g (f a)) = Quot.mk r a)
    (h2 : ∀ b, Quot.mk s (f (g b)) = Quot.mk s b) :
    numComponents r = numComponents s := by
  classical
  obtain ⟨e1⟩ := kq r
  obtain ⟨e2⟩ := kq s
  have e : Quot r ≃ Quot s := by
    refine ⟨Quot.lift (fun a => Quot.mk s (f a)) hf, Quot.lift (fun b => Quot.mk r (g b)) hg, ?_, ?_⟩
    · intro q; induction q using Quot.inductionOn; exact h1 _
    · intro q; induction q using Quot.inductionOn; exact h2 _
  unfold numComponents
  exact Fintype.card_congr (e1.trans (e.trans e2.symm))

lemma inv_zpow {α β : Type*} (p : Equiv.Perm α) (g : α → β) (h : ∀ x, g (p x) = g x)
    (n : ℤ) (x : α) : g ((p ^ n) x) = g x := by
  classical
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have := h (p⁻¹ x)
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    exact this.symm

lemma orb_inv {α β : Type*} (p : Equiv.Perm α) (g : α → β) (h : ∀ x, g (p x) = g x)
    (a b : α) (hab : (MulAction.orbitRel (Subgroup.zpowers p) α) a b) : g a = g b := by
  classical
  rw [MulAction.orbitRel_apply] at hab
  obtain ⟨⟨z, hz⟩, rfl⟩ := hab
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact inv_zpow p g h n b

lemma orb_step {α : Type*} (p : Equiv.Perm α) (x : α) :
    Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) α) (p x)
      = Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) α) x := by
  classical
  apply Quotient.sound
  show (MulAction.orbitRel (Subgroup.zpowers p) α) (p x) x
  rw [MulAction.orbitRel_apply]
  exact ⟨⟨p, Subgroup.mem_zpowers p⟩, rfl⟩

lemma no_eq {α : Type*} [Fintype α] (p : Equiv.Perm α) :
    numOrbits p = numComponents (fun a b => b = p a) := by
  classical
  unfold numOrbits numComponents
  apply Fintype.card_congr
  refine ⟨Quotient.lift (Quotient.mk (Relation.EqvGen.setoid (fun a b => b = p a))) ?_,
    Quotient.lift (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) α)) ?_, ?_, ?_⟩
  · intro a b hab
    refine orb_inv p _ (fun x => ?_) a b hab
    exact (Quotient.sound (Relation.EqvGen.rel x (p x) rfl)).symm
  · intro a b hab
    have hab' : Relation.EqvGen (fun a b => b = p a) a b := hab
    induction hab' with
    | rel x y h => rw [h]; exact (orb_step p x).symm
    | refl x => rfl
    | symm x y h ih => exact (ih h).symm
    | trans x y z h1 h2 ih1 ih2 => exact (ih1 h1).trans (ih2 h2)
  · intro q; induction q using Quotient.inductionOn; rfl
  · intro q; induction q using Quotient.inductionOn; rfl

lemma nc_disc {α : Type*} [Fintype α] (r : α → α → Prop) (h : ∀ a b, r a b → a = b) :
    numComponents r = Fintype.card α := by
  classical
  unfold numComponents
  symm
  apply Fintype.card_congr
  refine Equiv.ofBijective (Quotient.mk (Relation.EqvGen.setoid r)) ⟨?_, Quotient.mk_surjective⟩
  intro a b hab
  have hab' : Relation.EqvGen r a b := Quotient.exact hab
  induction hab' with
  | rel x y k => exact h x y k
  | refl x => rfl
  | symm x y k ih => exact (ih (Quotient.sound k)).symm
  | trans x y z k1 k2 ih1 ih2 => exact (ih1 (Quotient.sound k1)).trans (ih2 (Quotient.sound k2))

lemma nc_one {α : Type*} [Fintype α] (r : α → α → Prop) (a0 : α)
    (h : ∀ a, a = a0 ∨ r a0 a) : numComponents r = 1 := by
  classical
  unfold numComponents
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ a0, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h a =>
    rcases h a with rfl | k
    · rfl
    · exact (Quotient.sound (Relation.EqvGen.rel _ _ k)).symm

lemma nc_empty {α : Type*} [Fintype α] [IsEmpty α] (r : α → α → Prop) : numComponents r = 0 := by
  classical
  rw [nc_disc r (fun a => isEmptyElim a), Fintype.card_eq_zero]

lemma no_empty {α : Type*} [Fintype α] [IsEmpty α] (p : Equiv.Perm α) : numOrbits p = 0 := by
  classical
  rw [no_eq, nc_empty]

lemma fr_val {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (S : Finset α) (x : S)
    (k : ℕ) (h0 : 0 < k) (hk : k ≤ Fintype.card α) (hm : p^[k] x.val ∈ S)
    (hmin : ∀ n < k, 0 < n → p^[n] x.val ∉ S) :
    (firstReturn p S x).val = p^[k] x.val := by
  classical
  have : returnTime p S x = k := by
    unfold returnTime
    rw [Nat.find_eq_iff]
    exact ⟨⟨h0, hk, hm⟩, fun n hn h => hmin n hn h.1 h.2.2⟩
  show p^[returnTime p S x] x.val = _
  rw [this]

lemma fr_univ {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (x : (Finset.univ : Finset α)) : (firstReturn p Finset.univ x).val = p x.val := by
  classical
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x.val⟩
  rw [fr_val p _ x 1 one_pos this (Finset.mem_univ _) (fun n h1 h2 => by omega)]
  rfl

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma even_closed (M : CombMap D) (S : Finset D) (hS : M.IsEdgeClosed S) :
    2 * M.subEdgeCount S = S.card := by
  classical
  have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => M.α a) (fun _ _ => by decide)
      (fun a _ _ => M.α_ne a) (fun a ha => (hS a).mp ha) (fun a _ => M.α_inv a)
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff] at h
  unfold subEdgeCount
  omega

lemma iso_empty (M : CombMap D) : M.isoVertexCount ∅ = M.vertexCount := by
  classical
  unfold isoVertexCount vertexCount numOrbits
  simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false, Finset.sdiff_empty,
    Finset.card_univ]

lemma iso_zero (M : CombMap D) (S : Finset D)
    (h : ∀ x : D, ∃ d ∈ S, Quotient.mk (MulAction.orbitRel (Subgroup.zpowers M.σ) D) d
      = Quotient.mk (MulAction.orbitRel (Subgroup.zpowers M.σ) D) x) :
    M.isoVertexCount S = 0 := by
  classical
  unfold isoVertexCount
  simp only [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro q _
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  induction q using Quotient.inductionOn with
  | h a => exact h a

lemma comp_empty (M : CombMap D) : M.subCompComplementCount ∅ = M.compCount := by
  classical
  unfold subCompComplementCount compCount
  symm
  refine nc _ _ (fun d => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers M.φ) D) d)
    Quotient.out ?_ ?_ ?_ ?_
  all_goals
    have hφ : ∀ x, Quot.mk (fun a b => b = M.α a ∨ b = M.σ a) (M.φ x)
        = Quot.mk (fun a b => b = M.α a ∨ b = M.σ a) x := by
      intro x
      have a1 : Quot.mk (fun a b => b = M.α a ∨ b = M.σ a) x = Quot.mk _ (M.α x) :=
        Quot.sound (Or.inl rfl)
      have a2 : Quot.mk (fun a b => b = M.α a ∨ b = M.σ a) (M.α x) = Quot.mk _ (M.φ x) :=
        Quot.sound (Or.inr rfl)
      exact (a1.trans a2).symm
    have hout : ∀ d, Quot.mk (fun a b => b = M.α a ∨ b = M.σ a)
        (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers M.φ) D) d).out = Quot.mk _ d := by
      intro d
      exact orb_inv M.φ _ hφ _ _ (Quotient.exact (Quotient.out_eq _))
  · rintro a b (h | h)
    · exact Quot.sound ⟨a, Finset.notMem_empty _, rfl, by rw [h]⟩
    · have e : M.φ (M.α a) = M.σ a := by
        show M.σ (M.α (M.α a)) = M.σ a
        rw [M.α_inv]
      rw [h, ← e, orb_step]
      exact Quot.sound ⟨a, Finset.notMem_empty _, rfl, rfl⟩
  · rintro f1 f2 ⟨d, _, rfl, rfl⟩
    rw [hout, hout]
    exact Quot.sound (Or.inl rfl)
  · exact hout
  · intro q
    rw [Quotient.out_eq]

lemma empty_facts (M : CombMap D) (hE : M.IsEdgeClosed ∅) :
    M.subEdgeCount ∅ = 0 ∧
    M.subCompCount ∅ = M.vertexCount ∧
    M.subNullity ∅ = 0 ∧
    M.subBoundaryCount ∅ hE = M.vertexCount ∧
    M.subCompComplementCount ∅ = M.compCount ∧
    M.krushkalS ∅ hE = 0 ∧
    M.krushkalSPerp ∅ hE = 2 * (M.compCount : ℤ) - M.eulerChar := by
  classical
  have : IsEmpty (∅ : Finset D) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  have e1 : M.subEdgeCount ∅ = 0 := by simp [subEdgeCount]
  have e2 : M.subCompCount ∅ = M.vertexCount := by
    unfold subCompCount
    rw [nc_empty, iso_empty, zero_add]
  have e3 : M.subNullity ∅ = 0 := by
    unfold subNullity
    rw [e1, e2]; simp
  have e4 : M.subBoundaryCount ∅ hE = M.vertexCount := by
    unfold subBoundaryCount
    rw [no_empty, iso_empty, zero_add]
  have e5 := comp_empty M
  refine ⟨e1, e2, e3, e4, e5, ?_, ?_⟩
  · unfold krushkalS
    rw [e2, e3, e4]; simp
  · unfold krushkalSPerp
    rw [e5, e4, e1]; push_cast; ring

lemma full_facts (M : CombMap D) (hF : M.IsEdgeClosed Finset.univ) :
    M.subEdgeCount Finset.univ = M.edgeCount ∧
    M.subCompCount Finset.univ = M.compCount ∧
    M.subBoundaryCount Finset.univ hF = M.faceCount ∧
    M.subCompComplementCount Finset.univ = M.faceCount ∧
    M.krushkalS Finset.univ hF = 2 * (M.compCount : ℤ) - M.eulerChar ∧
    M.krushkalSPerp Finset.univ hF = 0 := by
  classical
  have e1 : M.subEdgeCount Finset.univ = M.edgeCount := rfl
  have iz : M.isoVertexCount Finset.univ = 0 :=
    iso_zero M _ (fun x => ⟨x, Finset.mem_univ _, rfl⟩)
  have e2 : M.subCompCount Finset.univ = M.compCount := by
    unfold subCompCount compCount
    rw [iz, add_zero]
    refine nc _ _ (fun a => a.val) (fun a => ⟨a, Finset.mem_univ _⟩) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    · intro a b h
      rw [fr_univ] at h
      exact Quot.sound h
    · intro a b h
      apply Quot.sound
      rw [fr_univ]
      exact h
  have e3 : M.subBoundaryCount Finset.univ hF = M.faceCount := by
    unfold subBoundaryCount faceCount
    rw [iz, add_zero, no_eq, no_eq]
    have key : ∀ x, ((M.subMap Finset.univ hF).φ x).val = M.φ x.val := by
      intro x
      exact fr_univ M.σ _
    refine nc _ _ (fun a => a.val) (fun a => ⟨a, Finset.mem_univ _⟩) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    · intro a b h
      apply Quot.sound
      rw [h, key]
    · intro a b h
      apply Quot.sound
      apply Subtype.ext
      rw [key]
      exact h
  have e4 : M.subCompComplementCount Finset.univ = M.faceCount := by
    unfold subCompComplementCount faceCount numOrbits
    refine (nc_disc _ ?_).trans (Fintype.card_congr (Equiv.refl _))
    rintro a b ⟨d, hd, _⟩
    exact absurd (Finset.mem_univ d) hd
  refine ⟨e1, e2, e3, e4, ?_, ?_⟩
  · unfold krushkalS subNullity eulerChar
    rw [e1, e2, e3]; ring
  · unfold krushkalSPerp eulerChar
    rw [e4, e3, e1]; ring

lemma one_orbit (p : Equiv.Perm (Fin 4)) (h : ∀ a : Fin 4, ∃ n : Fin 4, (p ^ n.val) 0 = a) :
    ∀ a : Fin 4, Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) (Fin 4)) a
      = Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) (Fin 4)) 0 := by
  classical
  intro a
  obtain ⟨n, hn⟩ := h a
  rw [← hn]
  apply Quotient.sound
  show (MulAction.orbitRel (Subgroup.zpowers p) (Fin 4)) _ _
  rw [MulAction.orbitRel_apply]
  exact ⟨⟨p ^ n.val, Subgroup.npow_mem_zpowers p n.val⟩, rfl⟩

lemma one_card (p : Equiv.Perm (Fin 4)) (h : ∀ a : Fin 4, ∃ n : Fin 4, (p ^ n.val) 0 = a) :
    numOrbits p = 1 := by
  classical
  unfold numOrbits
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ 0, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h a => exact one_orbit p h a

abbrev T := torusBouquet

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_137335.main := by
  show OMA.S_mo_137335.mainProp
  unfold OMA.S_mo_137335.mainProp
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ _ p S x
    refine ⟨?_, (OMA.S_mo_137335.CombMap.firstReturn p S).apply_symm_apply x,
      (OMA.S_mo_137335.CombMap.firstReturn p S).symm_apply_apply x⟩
    unfold OMA.S_mo_137335.CombMap.returnTime
    exact (Nat.find_spec (p := fun k => 0 < k ∧ k ≤ Fintype.card α ∧ (p^[k] x.val) ∈ S) _).2.1
  · intro α _ _ p x
    exact OMA_H_S.fr_univ p x
  · intro D _ _ M S hS
    exact OMA_H_S.even_closed M S hS
  · intro D _ _ M S hS
    unfold OMA.S_mo_137335.CombMap.krushkalS OMA.S_mo_137335.CombMap.krushkalSPerp OMA.S_mo_137335.CombMap.subNullity
    ring
  · intro D _ _ M
    exact OMA_H_S.empty_facts M _
  · intro D _ _ M
    exact OMA_H_S.full_facts M _
  · intro D _ _ M d
    unfold OMA.S_mo_137335.CombMap.krushkalPoly OMA.S_mo_137335.CombMap.krushkalPolyWith OMA.S_mo_137335.CombMap.krushkalPolyWithout
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  · have hcomp : OMA.S_mo_137335.CombMap.torusBouquet.compCount = 1 := by
      unfold OMA.S_mo_137335.CombMap.compCount
      have h : ∀ a : Fin 4, Quot.mk (fun a b => b = OMA_H_S.T.α a ∨ b = OMA_H_S.T.σ a) a = Quot.mk _ 0 := by
        have s : ∀ x, Quot.mk (fun a b => b = OMA_H_S.T.α a ∨ b = OMA_H_S.T.σ a) (OMA_H_S.T.σ x) = Quot.mk _ x :=
          fun x => (Quot.sound (r := fun a b => b = OMA_H_S.T.α a ∨ b = OMA_H_S.T.σ a) (a := x) (b := OMA_H_S.T.σ x) (Or.inr rfl)).symm
        intro a
        have h1 : OMA_H_S.T.σ 0 = 1 := by decide
        have h2 : OMA_H_S.T.σ 1 = 2 := by decide
        have h3 : OMA_H_S.T.σ 2 = 3 := by decide
        have q1 := s 0
        have q2 := s 1
        have q3 := s 2
        rw [h1] at q1
        rw [h2] at q2
        rw [h3] at q3
        fin_cases a
        · rfl
        · exact q1
        · exact q2.trans q1
        · exact q3.trans (q2.trans q1)
      unfold OMA.S_mo_137335.numComponents
      rw [Fintype.card_eq_one_iff]
      refine ⟨Quotient.mk _ (0 : Fin 4), fun q => ?_⟩
      induction q using Quotient.inductionOn with
      | h a => exact Quotient.sound (Quot.eqvGen_exact (h a))
    have hv : OMA_H_S.T.vertexCount = 1 := OMA_H_S.one_card _ (by decide)
    have hf : OMA_H_S.T.faceCount = 1 := OMA_H_S.one_card _ (by decide)
    have he : OMA_H_S.T.edgeCount = 2 := rfl
    have hchi : OMA_H_S.T.eulerChar = 0 := by
      unfold OMA.S_mo_137335.CombMap.eulerChar
      rw [hv, he, hf]; rfl
    refine ⟨hv, he, hf, hcomp, hchi, ?_⟩
    have mid : ∀ S : Finset (Fin 4), (S = {0, 2} ∨ S = {1, 3}) →
        OMA_H_S.T.termOf S = AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 1 0 0) (-1) := by
      intro S hS
      have hc : OMA_H_S.T.IsEdgeClosed S := by
        unfold OMA.S_mo_137335.CombMap.IsEdgeClosed
        rcases hS with rfl | rfl <;> decide
      have p1 : ∀ x ∈ S, OMA_H_S.T.σ x ∉ S := by rcases hS with rfl | rfl <;> decide
      have p2 : ∀ x ∈ S, OMA_H_S.T.σ (OMA_H_S.T.σ x) = OMA_H_S.T.α x := by
        rcases hS with rfl | rfl <;> decide
      have fr : ∀ x : S, (OMA.S_mo_137335.CombMap.firstReturn OMA_H_S.T.σ S x).val = OMA_H_S.T.α x.val := by
        intro x
        have q : OMA_H_S.T.σ^[2] x.val = OMA_H_S.T.α x.val := p2 _ x.2
        rw [OMA_H_S.fr_val OMA_H_S.T.σ S x 2 (by norm_num) (by simp) (by rw [q]; exact (hc _).mp x.2), q]
        intro n h1 h2
        have : n = 1 := by omega
        subst this
        exact p1 _ x.2
      have hcard : S.card = 2 := by rcases hS with rfl | rfl <;> rfl
      obtain ⟨a0, ha0⟩ : ∃ a, a ∈ S := Finset.card_pos.mp (by omega)
      have e1 : OMA_H_S.T.subEdgeCount S = 1 := by
        unfold OMA.S_mo_137335.CombMap.subEdgeCount
        rw [hcard]
      have iz : OMA_H_S.T.isoVertexCount S = 0 := by
        apply OMA_H_S.iso_zero
        intro x
        have o := OMA_H_S.one_orbit OMA_H_S.T.σ (by decide)
        exact ⟨a0, ha0, (o a0).trans (o x).symm⟩
      have e2 : OMA_H_S.T.subCompCount S = 1 := by
        unfold OMA.S_mo_137335.CombMap.subCompCount
        rw [iz, add_zero]
        refine OMA_H_S.nc_one _ ⟨a0, ha0⟩ (fun a => ?_)
        have two : ∀ x ∈ S, ∀ y ∈ S, x = y ∨ x = OMA_H_S.T.α y := by
          rcases hS with rfl | rfl <;> decide
        rcases two a.val a.2 a0 ha0 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl h)
      have e3 : OMA_H_S.T.subBoundaryCount S hc = 2 := by
        unfold OMA.S_mo_137335.CombMap.subBoundaryCount
        rw [iz, add_zero, OMA_H_S.no_eq, OMA_H_S.nc_disc, Fintype.card_coe, hcard]
        intro a b h
        rw [h]
        apply Subtype.ext
        refine Eq.symm ((fr _).trans ?_)
        exact OMA_H_S.T.α_inv _
      have e4 : OMA_H_S.T.subCompComplementCount S = 1 := by
        unfold OMA.S_mo_137335.CombMap.subCompComplementCount
        have o := OMA_H_S.one_orbit OMA_H_S.T.φ (by decide)
        refine OMA_H_S.nc_one _ (Quotient.mk _ (0 : Fin 4)) (fun q => Or.inl ?_)
        induction q using Quotient.inductionOn with
        | h a => exact o a
      have n1 : OMA_H_S.T.subNullity S = 1 := by
        unfold OMA.S_mo_137335.CombMap.subNullity
        rw [e1, hv, e2]; rfl
      have s1 : OMA_H_S.T.krushkalS S hc = 0 := by
        unfold OMA.S_mo_137335.CombMap.krushkalS
        rw [e2, n1, e3]; rfl
      have t1 : OMA_H_S.T.krushkalSPerp S hc = 0 := by
        unfold OMA.S_mo_137335.CombMap.krushkalSPerp
        rw [e4, e3, hchi, hv, e1]; rfl
      unfold OMA.S_mo_137335.CombMap.termOf
      rw [dif_pos hc, n1, s1, t1, he, e1]
      rfl
    have hE : OMA_H_S.T.IsEdgeClosed ∅ := fun _ => by simp
    have hF : OMA_H_S.T.IsEdgeClosed Finset.univ := fun _ => by simp
    have tE : OMA_H_S.T.termOf ∅ = AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 0 0 2) 1 := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := OMA_H_S.empty_facts OMA_H_S.T hE
      have hcomp' : OMA_H_S.T.compCount = 1 := hcomp
      unfold OMA.S_mo_137335.CombMap.termOf
      rw [dif_pos hE, a3, a6, a7, a1, hcomp', hchi, he]
      rfl
    have tF : OMA_H_S.T.termOf Finset.univ = AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 2 2 0) 1 := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := OMA_H_S.full_facts OMA_H_S.T hF
      have hcomp' : OMA_H_S.T.compCount = 1 := hcomp
      have n1 : OMA_H_S.T.subNullity Finset.univ = 2 := by
        unfold OMA.S_mo_137335.CombMap.subNullity
        rw [a1, a2, hcomp', he, hv]; rfl
      unfold OMA.S_mo_137335.CombMap.termOf
      rw [dif_pos hF, n1, a5, a6, a1, hcomp', hchi, he]
      rfl
    have red : OMA_H_S.T.krushkalPoly = ∑ S ∈ ({∅, {0, 2}, {1, 3}, Finset.univ} : Finset (Finset (Fin 4))),
        OMA_H_S.T.termOf S := by
      unfold OMA.S_mo_137335.CombMap.krushkalPoly
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hS
      unfold OMA.S_mo_137335.CombMap.termOf
      rw [dif_neg]
      intro hc
      have key : ∀ S : Finset (Fin 4), (∀ d, d ∈ S ↔ OMA_H_S.T.α d ∈ S) →
          S ∈ ({∅, {0, 2}, {1, 3}, Finset.univ} : Finset (Finset (Fin 4))) := by decide
      exact hS (key S hc)
    show OMA_H_S.T.krushkalPoly = _
    rw [red, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, tE, tF,
      mid {0, 2} (Or.inl rfl), mid {1, 3} (Or.inr rfl)]
    have : (AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 1 0 0) (-2) : AddMonoidAlgebra ℤ (Fin 3 → ℤ))
        = AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 1 0 0) (-1)
          + AddMonoidAlgebra.single (OMA.S_mo_137335.CombMap.exp3 1 0 0) (-1) := by
      rw [← AddMonoidAlgebra.single_add]; rfl
    rw [this]
    abel
