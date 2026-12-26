import OMAStatements.S_mo_141056
import Mathlib

open FirstOrder FirstOrder.Language OMA.S_mo_141056

namespace OMA_Helpers

def plus : Lan.Functions 2 := AddFn.add

theorem z2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

theorem two {N : Type} [AddCommGroup N] [Module (ZMod 2) N] (z : N) : z + z = 0 := by
  rw [← two_smul (ZMod 2) z, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem realize_congr {L : FirstOrder.Language.{0,0}} {M β : Type} [DecidableEq β] [L.Structure M]
    (φ : L.Formula β) (v w : β → M)
    (h : ∀ i ∈ BoundedFormula.freeVarFinset (L := L) (α := β) (n := 0) φ, v i = w i) :
    φ.Realize v ↔ φ.Realize w := by
  have h1 := BoundedFormula.realize_restrictFreeVar (L := L) (M := M) (φ := φ) (f := id) (v := fun i => v i.1) v (xs := default) (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (L := L) (M := M) (φ := φ) (f := id) (v := fun i => v i.1) w (xs := default) (fun i => h _ i.2)
  exact h1.symm.trans h2

theorem exists_aut {N : Type} [AddCommGroup N] [Module (ZMod 2) N] [Lan.Structure N]
    (hadd : ∀ v : Fin 2 → N, Structure.funMap plus v = v 0 + v 1) (W : Submodule (ZMod 2) N)
    {x y : N} (hx : x ∉ W) (hy : y ∉ W) :
    ∃ g : N ≃[Lan] N, g x = y ∧ ∀ w ∈ W, g w = w := by
  have hx' : x ∉ W ⊔ Submodule.span (ZMod 2) {x + y} := by
    intro h
    obtain ⟨w, hw, z, hz, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rcases z2 c with rfl | rfl
    · apply hx; rw [← e]; simpa using hw
    · apply hy
      have h3 : w + y = 0 := by
        rw [one_smul, add_left_comm] at e
        simpa using e
      have : y = w := add_right_cancel ((two y).trans h3.symm)
      rwa [this]
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  have hk : ∀ z ∈ W ⊔ Submodule.span (ZMod 2) {x + y}, f z = 0 := fun z hz => by
    have : f z ∈ Submodule.map f (W ⊔ Submodule.span (ZMod 2) {x + y}) := ⟨z, hz, rfl⟩
    rw [hm] at this; simpa using this
  have hd : f (x + y) = 0 := hk _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hfx : f x = 1 := (z2 _).resolve_left hf
  let T : N → N := fun v => v + f v • (x + y)
  have hT : ∀ v, T (T v) = v := fun v => by
    simp only [T]
    rw [map_add, map_smul, hd, smul_zero, add_zero, add_assoc, two, add_zero]
  refine ⟨{ toFun := T, invFun := T, left_inv := hT, right_inv := hT, map_fun' := ?_, map_rel' := ?_ }, ?_, ?_⟩
  · intro n p v
    cases p
    change T (Structure.funMap plus v) = Structure.funMap plus (T ∘ v)
    rw [hadd, hadd]
    simp only [T, map_add, Function.comp, add_smul]
    abel
  · intro n r; exact r.elim
  · change x + f x • (x + y) = y
    rw [hfx, one_smul, ← add_assoc, two, zero_add]
  · intro w hw
    change w + f w • (x + y) = w
    rw [hk w (Submodule.mem_sup_left hw), zero_smul, add_zero]

theorem inv {N : Type} [AddCommGroup N] [Module (ZMod 2) N] [Lan.Structure N]
    (hadd : ∀ v : Fin 2 → N, Structure.funMap plus v = v 0 + v 1) {A S : Set N}
    (hS : A.Definable₁ Lan S) : ∃ F : Set N, F ⊆ A ∧ F.Finite ∧
      ∀ x y, x ∉ Submodule.span (ZMod 2) F → y ∉ Submodule.span (ZMod 2) F → x ∈ S → y ∈ S := by
  classical
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hS
  have key : ∀ z, z ∈ S ↔ φ.Realize (Sum.elim (fun a : A => (a : N)) (fun _ : Fin 1 => z)) := fun z => by
    have := Set.ext_iff.1 hφ (fun _ => z)
    exact this
  let D := BoundedFormula.freeVarFinset (L := Lan) (n := 0) φ
  refine ⟨{a | ∃ h : a ∈ A, (Sum.inl ⟨a, h⟩ : A ⊕ Fin 1) ∈ D}, fun a h => h.1, ?_, ?_⟩
  · refine (D.finite_toSet.image (Sum.elim (fun a : A => (a : N)) (fun _ => 0))).subset ?_
    rintro a ⟨h, h'⟩
    exact ⟨_, h', rfl⟩
  · intro x y hx hy hxS
    obtain ⟨g, hg, hW⟩ := exists_aut hadd _ hx hy
    rw [key] at hxS ⊢
    rw [← StrongHomClass.realize_formula g] at hxS
    refine (realize_congr φ _ _ ?_).1 hxS
    rintro (a | i) hi
    · exact hW _ (Submodule.subset_span ⟨a.2, hi⟩)
    · exact hg

theorem haddV : ∀ v : Fin 2 → V, Structure.funMap plus v = v 0 + v 1 := fun _ => rfl

theorem finite_span {N : Type} [AddCommGroup N] [Module (ZMod 2) N] {F : Set N} (hF : F.Finite) :
    (Submodule.span (ZMod 2) F : Set N).Finite := by
  have := Module.Finite.span_of_finite (ZMod 2) hF
  have : Finite (Submodule.span (ZMod 2) F) := Module.finite_of_finite (ZMod 2)
  exact Set.toFinite _

theorem sm : StronglyMinimal Lan V := by
  intro N _ hN
  have hE : N ≅[Lan] V := hN
  have hinf : Infinite N := hE.symm.infinite
  refine ⟨hinf, ?_⟩
  let p : N → N → N := fun a b => Structure.funMap plus ![a, b]
  have hassoc : ∀ a b c, p (p a b) c = p a (p b c) := by
    let φ : Lan.Sentence := ∀' ∀' ∀' ((plus.apply₂ (plus.apply₂ (&0) (&1)) (&2)) =' (plus.apply₂ (&0) (plus.apply₂ (&1) (&2))))
    have h := (hE.realize_sentence φ).2 (by
      simp [φ, Sentence.Realize, Formula.Realize, haddV, Fin.snoc, add_assoc])
    simpa [φ, Sentence.Realize, Formula.Realize, Fin.snoc] using h
  have hcomm : ∀ a b, p a b = p b a := by
    let φ : Lan.Sentence := ∀' ∀' ((plus.apply₂ (&0) (&1)) =' (plus.apply₂ (&1) (&0)))
    have h := (hE.realize_sentence φ).2 (by
      simp [φ, Sentence.Realize, Formula.Realize, haddV, Fin.snoc, add_comm])
    simpa [φ, Sentence.Realize, Formula.Realize, Fin.snoc] using h
  have htwo : ∀ a b, p (p a a) b = b := by
    let φ : Lan.Sentence := ∀' ∀' ((plus.apply₂ (plus.apply₂ (&0) (&0)) (&1)) =' (&1))
    have h := (hE.realize_sentence φ).2 (by
      simp [φ, Sentence.Realize, Formula.Realize, haddV, Fin.snoc, two])
    simpa [φ, Sentence.Realize, Formula.Realize, Fin.snoc] using h
  obtain ⟨o⟩ : Nonempty N := inferInstance
  have hoo : ∀ a, p a a = p o o := fun a => by
    rw [← htwo o (p a a), hcomm, htwo]
  letI : Zero N := ⟨p o o⟩
  letI : Add N := ⟨p⟩
  letI : Neg N := ⟨id⟩
  letI : AddCommGroup N :=
    { add_assoc := hassoc
      add_comm := hcomm
      zero_add := htwo o
      add_zero := fun a => (hcomm _ _).trans (htwo o a)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := hoo }
  letI : Module (ZMod 2) N := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]; exact hoo x)
  have hadd : ∀ v : Fin 2 → N, Structure.funMap plus v = v 0 + v 1 := fun v => by
    change _ = Structure.funMap plus ![v 0, v 1]
    congr 1; ext i; fin_cases i <;> rfl
  intro S hS
  obtain ⟨F, -, hF, h⟩ := inv hadd hS
  by_cases hc : ∃ x ∈ S, x ∉ Submodule.span (ZMod 2) F
  · obtain ⟨x, hx, hx'⟩ := hc
    right
    refine (finite_span hF).subset fun y hy => ?_
    by_contra hy'
    exact hy (h x y hx' hy' hx)
  · left
    push Not at hc
    exact (finite_span hF).subset hc

theorem sat : Saturated Lan V := by
  intro A hA 𝒮 hS hfip
  have hAf : A.Finite := by
    rw [Cardinal.mk_eq_aleph0 V, Cardinal.lt_aleph0_iff_set_finite] at hA
    exact hA
  have hW := finite_span hAf
  by_cases hc : ∃ S ∈ 𝒮, S.Finite
  · obtain ⟨S, hSS, hSf⟩ := hc
    by_contra hno
    push Not at hno
    choose T hT hT' using hno
    classical
    obtain ⟨x, hx⟩ := hfip (insert S (hSf.toFinset.image T)) (by
      intro U hU
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hU
      rcases hU with rfl | ⟨x, -, rfl⟩
      · exact hSS
      · exact hT x)
    have hxS := hx S (by simp)
    exact hT' x (hx (T x) (by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (by simpa using hxS)))
  · push Not at hc
    obtain ⟨y, hy⟩ := hW.infinite_compl.nonempty
    refine ⟨y, fun S hSS => ?_⟩
    obtain ⟨F, hFA, hF, h⟩ := inv haddV (hS S hSS)
    have hle := Submodule.span_mono (R := ZMod 2) hFA
    obtain ⟨x, hx, hx'⟩ := (show S.Infinite from hc S hSS).exists_notMem_finite (finite_span hF)
    exact h x y hx' (fun h' => hy (hle h')) hx

theorem acl_eq (A : Set V) : acl Lan A = Submodule.span (ZMod 2) A := by
  apply Set.Subset.antisymm
  · rintro x ⟨S, hS, hSf, hx⟩
    by_contra hx'
    obtain ⟨F, hFA, hF, h⟩ := inv haddV hS
    have hle := Submodule.span_mono (R := ZMod 2) hFA
    have h1 : (Submodule.span (ZMod 2) F : Set V)ᶜ ⊆ S := fun y hy => h x y (fun h' => hx' (hle h')) hy hx
    exact (finite_span hF).infinite_compl (hSf.subset h1)
  · intro x hx
    have key : ∃ t : Lan.Term (A ⊕ Fin 1), ∀ v : Fin 1 → V, t.realize (Sum.elim (fun a : A => (a : V)) v) = x := by
      induction hx using Submodule.span_induction with
      | mem x h => exact ⟨Term.var (Sum.inl ⟨x, h⟩), fun v => rfl⟩
      | zero =>
        refine ⟨plus.apply₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)), fun v => ?_⟩
        simp [haddV, two]
      | add x y _ _ hx hy =>
        obtain ⟨s, hs⟩ := hx
        obtain ⟨t, ht⟩ := hy
        refine ⟨plus.apply₂ s t, fun v => ?_⟩
        simp [haddV, hs, ht]
      | smul c x _ hx =>
        rcases z2 c with rfl | rfl
        · refine ⟨plus.apply₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)), fun v => ?_⟩
          simp [haddV, two]
        · simpa using hx
    obtain ⟨t, ht⟩ := key
    refine ⟨{x}, ?_, Set.finite_singleton x, rfl⟩
    refine Set.definable_iff_exists_formula_sum.2 ⟨(Term.var (Sum.inr 0)).equal t, ?_⟩
    ext v
    simp [Formula.realize_equal, ht]

theorem gen (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Finite B] (A : Submodule (ZMod 2) B)
    (f : A →ₗ[ZMod 2] V) (hf : Function.Injective f) :
    ∃ g : B →ₗ[ZMod 2] V, Function.Injective g ∧ ∀ a : A, g a = f a := by
  obtain ⟨C, hC⟩ := A.exists_isCompl
  obtain ⟨U, hU⟩ := (LinearMap.range f).exists_isCompl
  have hUi : ¬ Module.Finite (ZMod 2) U := by
    intro h
    have : Finite U := Module.finite_of_finite (ZMod 2)
    have h2 : Finite (LinearMap.range f) := Set.finite_range f
    have : Finite V := Finite.of_equiv _ (Submodule.prodEquivOfIsCompl _ _ hU).toEquiv
    exact not_finite V
  have hr : Module.rank (ZMod 2) C ≤ Module.rank (ZMod 2) U := by
    refine (Module.rank_lt_aleph0 (ZMod 2) C).le.trans ?_
    by_contra h
    exact hUi (Module.rank_lt_aleph0_iff.1 (not_le.1 h))
  obtain ⟨h, hh⟩ := rank_le_iff_exists_linearMap.1 hr
  let k : (A × C) →ₗ[ZMod 2] V := f.coprod (U.subtype ∘ₗ h)
  have hk : Function.Injective k := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, c⟩ e
    have e : f a + (h c : V) = 0 := e
    have h1 : f a ∈ U := by
      rw [eq_neg_of_add_eq_zero_left e]; exact U.neg_mem (h c).2
    have h2 : f a = 0 := Submodule.disjoint_def.1 hU.disjoint _ ⟨a, rfl⟩ h1
    have h3 : h c = 0 := by
      apply Subtype.ext; simpa [h2] using e
    have ha : a = 0 := hf (h2.trans (map_zero f).symm)
    have hc : c = 0 := hh (h3.trans (map_zero h).symm)
    rw [ha, hc]; rfl
  refine ⟨k ∘ₗ (Submodule.prodEquivOfIsCompl _ _ hC).symm.toLinearMap,
    hk.comp (Submodule.prodEquivOfIsCompl _ _ hC).symm.injective, fun a => ?_⟩
  have : (Submodule.prodEquivOfIsCompl _ _ hC).symm (a : B) = (a, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hC a
  simp [this, k]

abbrev P := Fin 3 → ZMod 2

def fn : Fin 4 → P → ZMod 2 := fun i v => ![v 0, v 1, v 2, v 0 + v 1 + v 2] i

def K (s : Finset (Fin 4)) : Submodule (ZMod 2) P where
  carrier := {v | ∀ i ∈ s, fn i v = 0}
  zero_mem' := by intro i _; fin_cases i <;> simp [fn]
  add_mem' := by
    intro a b ha hb i hi
    have h : fn i (a + b) = fn i a + fn i b := by fin_cases i <;> simp [fn] <;> ring
    rw [h, ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    have h : fn i (c • a) = c * fn i a := by fin_cases i <;> simp [fn] <;> ring
    rw [h, ha i hi, mul_zero]

def d (s : Finset (Fin 4)) : ℕ := 3 - s.card

theorem cardK (s : Finset (Fin 4)) : Nat.card (K s) = 2 ^ d s := by
  have : ∀ s : Finset (Fin 4), Fintype.card {v : P // ∀ i ∈ s, fn i v = 0} = 2 ^ d s := by
    decide +kernel
  rw [← this s, ← Nat.card_eq_fintype_card]
  rfl

theorem sumd : ¬ ∑ s : Finset (Fin 4), (-1 : ℤ) ^ s.card * (d s : ℤ) ≤ 0 := by
  decide +kernel

theorem dim_eq (W : Submodule (ZMod 2) V) [Finite W] (k : ℕ) (h : Nat.card W = 2 ^ k) :
    dim Lan (W : Set V) = k := by
  have hk : Module.finrank (ZMod 2) W = k := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [h, Nat.card_zmod] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  have hW : W.FG := Module.Finite.iff_fg.1 inferInstance
  unfold dim
  apply le_antisymm
  · apply Nat.sInf_le
    classical
    let b := Module.finBasis (ZMod 2) W
    have hb : Function.Injective (fun i => (b i : V)) := Subtype.val_injective.comp b.injective
    refine ⟨Finset.univ.image (fun i => (b i : V)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hb]
      simp [hk]
    · rw [acl_eq]
      congr 1
      have := congrArg (Submodule.map W.subtype) b.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
      simpa [Function.comp_def] using this
  · have hne : {n | ∃ B : Finset V, B.card = n ∧ acl Lan (B : Set V) = W}.Nonempty := by
      obtain ⟨B, hB⟩ := hW
      exact ⟨_, B, rfl, by rw [acl_eq, hB]⟩
    obtain ⟨B, hB, hB'⟩ := Nat.sInf_mem hne
    rw [← hB, ← hk]
    rw [acl_eq] at hB'
    rw [← SetLike.coe_injective hB']
    exact finrank_span_finset_le_card B

theorem notflat : ¬ Flat Lan V := by
  intro hF
  obtain ⟨ι, hι, -⟩ := gen P ⊥ 0 (Function.injective_of_subsingleton _)
  let E : Fin 4 → Set V := fun i => (K {i}).map ι
  have hpart : ∀ s, part Lan E s = ((K s).map ι : Submodule (ZMod 2) V) := by
    intro s
    ext x
    by_cases hs : s = ∅
    · subst hs
      have h1 : x ∈ part Lan E ∅ ↔ x ∈ acl Lan (⋃ i, E i) := by simp [part]
      rw [h1, acl_eq]
      have h2 : Submodule.span (ZMod 2) (⋃ i, E i) = (K ∅).map ι := by
        apply le_antisymm
        · rw [Submodule.span_le]
          refine Set.iUnion_subset fun i => ?_
          exact Submodule.map_mono (fun v _ j hj => absurd hj (Finset.notMem_empty j))
        · rintro _ ⟨v, -, rfl⟩
          have : v = ![0, v 1, v 2] + ![v 0, 0, 0] := by
            ext i; fin_cases i <;> simp
          rw [this, map_add]
          refine add_mem (Submodule.subset_span (Set.mem_iUnion.2 ⟨0, _, ?_, rfl⟩))
            (Submodule.subset_span (Set.mem_iUnion.2 ⟨1, _, ?_, rfl⟩))
          · intro j hj; rw [Finset.mem_singleton.1 hj]; simp [fn]
          · intro j hj; rw [Finset.mem_singleton.1 hj]; simp [fn]
      rw [h2]
    · have h1 : x ∈ part Lan E s ↔ ∀ i ∈ s, x ∈ E i := by simp [part, hs]
      rw [h1]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs
        obtain ⟨v, hv, rfl⟩ := h i hi
        refine ⟨v, fun j hj => ?_, rfl⟩
        obtain ⟨w, hw, e⟩ := h j hj
        rw [← hι e]
        exact hw j (Finset.mem_singleton_self j)
      · rintro ⟨v, hv, rfl⟩ i hi
        exact ⟨v, fun j hj => by rw [Finset.mem_singleton.1 hj]; exact hv i hi, rfl⟩
  have hfin : ∀ s, Finite ((K s).map ι) := fun s =>
    ((Set.toFinite (K s : Set P)).image ι).to_subtype
  have h := hF (Fin 4) E (fun i => by
    have := hfin {i}
    obtain ⟨B, hB⟩ : ((K {i}).map ι).FG := Module.Finite.iff_fg.1 inferInstance
    exact ⟨B, by rw [acl_eq, hB]⟩)
  have hdim : ∀ s, dim Lan (part Lan E s) = d s := fun s => by
    rw [hpart]
    have := hfin s
    apply dim_eq
    rw [← cardK s]
    exact Nat.card_congr (Submodule.equivMapOfInjective ι hι (K s)).toEquiv.symm
  apply sumd
  simp only [hdim] at h
  convert h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_141056.main := by
  refine ⟨?_, OMA_Helpers.acl_eq, OMA_Helpers.sm, OMA_Helpers.sat, OMA_Helpers.notflat⟩
  intro B _ _ _ A f hf
  exact OMA_Helpers.gen B A f hf
