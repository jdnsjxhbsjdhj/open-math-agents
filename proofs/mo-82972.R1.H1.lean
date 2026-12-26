import OMAReductions.R_mo_82972_R1

-- Credit: @bigdegenenergy
open FirstOrder FirstOrder.Language OMA.S_mo_82972

private theorem zf_large : ModelsZF ZFSet.Mem := by
  classical
  refine ⟨fun _ _ h => ZFSet.ext h, ⟨∅, ZFSet.notMem_empty⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨{a,b}, fun _ => ZFSet.mem_pair⟩
  · intro a
    exact ⟨ZFSet.sUnion a, fun _ => ZFSet.mem_sUnion⟩
  · intro a
    exact ⟨a.powerset, fun _ => ZFSet.mem_powerset⟩
  · refine ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩, ?_⟩
    intro x hx
    exact ⟨insert x x, fun y => ZFSet.mem_insert_iff.trans or_comm, ZFSet.omega_succ hx⟩
  · intro a ha
    obtain ⟨x, hx, h⟩ := ZFSet.regularity a (by rintro rfl; obtain ⟨y,hy⟩ := ha; exact ZFSet.notMem_empty y hy)
    exact ⟨x, hx, fun y hy hyx => ZFSet.notMem_empty y (h ▸ ZFSet.mem_inter.mpr ⟨hy,hyx⟩)⟩
  · intro n φ v a
    exact ⟨a.sep (fun x => Satisfies ZFSet.Mem φ (Fin.cons x v)), fun _ => ZFSet.mem_sep⟩
  · intro n φ v a h
    let f : a → ZFSet := fun x => (h x.1 x.2).exists.choose
    refine ⟨ZFSet.range f, fun y => ZFSet.mem_range.trans ?_⟩
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, (h x.1 x.2).exists.choose_spec⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x,hx⟩, (h x hx).unique (h x hx).exists.choose_spec hy⟩

private theorem zf_pair {p a b : ZFSet} : IsPair ZFSet.Mem p a b ↔ p = {a,b} :=
  ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_pair.symm,
    fun h => h.symm ▸ fun _ => ZFSet.mem_pair⟩

private theorem zf_ordered {p a b : ZFSet} : IsOrderedPair ZFSet.Mem p a b ↔ p = ZFSet.pair a b := by
  simp [IsOrderedPair, zf_pair, ZFSet.pair, ZFSet.pair_eq_singleton]

private theorem zf_card {a b : ZFSet} (g : a ↪ b) : CardLE ZFSet.Mem a b := by
  let f := ZFSet.range (fun x : a => ZFSet.pair x.1 (g x).1)
  have hr (x y : ZFSet) : Related ZFSet.Mem f x y ↔ ∃ i : a, i.1 = x ∧ (g i).1 = y := by
    simp [Related, zf_ordered, f, ZFSet.Mem, ZFSet.mem_range, ZFSet.pair_inj]
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨x.1, (g x).1, x.2, zf_ordered.mpr rfl⟩
  · intro x hx
    refine ⟨(g ⟨x,hx⟩).1, (hr _ _).mpr ⟨⟨x,hx⟩,rfl,rfl⟩, ?_⟩
    intro y hy
    obtain ⟨i, hi, hy'⟩ := (hr _ _).mp hy
    have e : i = ⟨x,hx⟩ := Subtype.ext hi
    simpa [e] using hy'.symm
  · intro x y h
    obtain ⟨i, _, rfl⟩ := (hr _ _).mp h
    exact (g i).2
  · intro x x' y h h'
    obtain ⟨i, rfl, hi⟩ := (hr _ _).mp h
    obtain ⟨j, rfl, hj⟩ := (hr _ _).mp h'
    exact congrArg Subtype.val (g.injective (Subtype.ext (hi.trans hj.symm)))

private theorem zf_total (a b : ZFSet) : CardLE ZFSet.Mem a b ∨ CardLE ZFSet.Mem b a := by
  rcases le_total (Cardinal.mk a) (Cardinal.mk b) with h | h
  · exact Or.inl (zf_card ((Cardinal.le_def a b).mp h).some)
  · exact Or.inr (zf_card ((Cardinal.le_def b a).mp h).some)

universe u v

section Formulas

variable {M : Type u} {N : Type v} {E : M → M → Prop} {D : N → N → Prop}
variable {α : Type}

/-- A common formula for predicates in the two membership structures. -/
private def Enc (E : M → M → Prop) (D : N → N → Prop)
    (P : (α → M) → Prop) (Q : (α → N) → Prop) : Prop :=
  ∃ φ : setLanguage.Formula α,
    (∀ w, (letI := setStructure E; φ.Realize w) ↔ P w) ∧
    (∀ w, (letI := setStructure D; φ.Realize w) ↔ Q w)

private theorem enc_mem (i j : α) : Enc E D (fun w => E (w i) (w j)) (fun w => D (w i) (w j)) :=
  ⟨Relations.formula₂ (L := setLanguage) MemSymbol.mem (.var i) (.var j), fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private theorem enc_eq (i j : α) : Enc E D (fun w => w i = w j) (fun w => w i = w j) :=
  ⟨Term.equal (.var i) (.var j), fun _ => Iff.rfl, fun _ => Iff.rfl⟩

variable {P R : (α → M) → Prop} {Q T : (α → N) → Prop}

private theorem enc_and (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ∧ R w) (fun w => Q w ∧ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p ⊓ q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_inf.trans (and_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_inf.trans (and_congr (hp' w) (hq' w))

private theorem enc_or (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ∨ R w) (fun w => Q w ∨ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p ⊔ q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_sup.trans (or_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_sup.trans (or_congr (hp' w) (hq' w))

private theorem enc_imp (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w → R w) (fun w => Q w → T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p.imp q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_imp.trans (imp_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_imp.trans (imp_congr (hp' w) (hq' w))

private theorem enc_iff (h : Enc E D P Q) (k : Enc E D R T) :
    Enc E D (fun w => P w ↔ R w) (fun w => Q w ↔ T w) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := k
  refine ⟨p.iff q, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_iff.trans (iff_congr (hp w) (hq w))
  · letI := setStructure D
    exact Formula.realize_iff.trans (iff_congr (hp' w) (hq' w))

private theorem enc_not (h : Enc E D P Q) : Enc E D (fun w => ¬ P w) (fun w => ¬ Q w) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.not, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_not.trans (not_congr (hp w))
  · letI := setStructure D
    exact Formula.realize_not.trans (not_congr (hp' w))

variable {B : (α → M) → M → Prop} {C : (α → N) → N → Prop}

private theorem enc_all (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∀ x, B w x) (fun w => ∀ x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iAlls, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iAlls.trans ?_
    exact ⟨fun h x => (hp (Sum.elim w (fun _ => x))).mp (h _),
      fun h x => (hp (Sum.elim w x)).mpr (h (x ()))⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iAlls.trans ?_
    exact ⟨fun h x => (hp' (Sum.elim w (fun _ => x))).mp (h _),
      fun h x => (hp' (Sum.elim w x)).mpr (h (x ()))⟩

private theorem enc_ex (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∃ x, B w x) (fun w => ∃ x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExs, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iExs.trans ?_
    exact ⟨fun ⟨x, hx⟩ => ⟨x (), (hp _).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨fun _ => x, (hp _).mpr hx⟩⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iExs.trans ?_
    exact ⟨fun ⟨x, hx⟩ => ⟨x (), (hp' _).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨fun _ => x, (hp' _).mpr hx⟩⟩

private theorem enc_unique (h : Enc E D
    (fun w => B (w ∘ Sum.inl) (w (.inr ()))) (fun w => C (w ∘ Sum.inl) (w (.inr ())))) :
    Enc E D (fun w => ∃! x, B w x) (fun w => ∃! x, C w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExsUnique, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    refine BoundedFormula.realize_iExsUnique.trans ?_
    exact ⟨fun ⟨x,hx,hu⟩ => ⟨x (), (hp _).mp hx,
      fun y hy => congrFun (hu (fun _ => y) ((hp _).mpr hy)) ()⟩,
      fun ⟨x,hx,hu⟩ => ⟨fun _ => x, (hp _).mpr hx,
        fun y hy => funext fun i => by cases i; exact hu _ ((hp _).mp hy)⟩⟩
  · letI := setStructure D
    refine BoundedFormula.realize_iExsUnique.trans ?_
    exact ⟨fun ⟨x,hx,hu⟩ => ⟨x (), (hp' _).mp hx,
      fun y hy => congrFun (hu (fun _ => y) ((hp' _).mpr hy)) ()⟩,
      fun ⟨x,hx,hu⟩ => ⟨fun _ => x, (hp' _).mpr hx,
        fun y hy => funext fun i => by cases i; exact hu _ ((hp' _).mp hy)⟩⟩

private theorem enc_sat {n : ℕ} (φ : setLanguage.Formula (Fin n)) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (w ∘ f)) (fun w => Satisfies D φ (w ∘ f)) := by
  refine ⟨φ.relabel f, fun w => ?_, fun w => ?_⟩
  · letI := setStructure E
    exact Formula.realize_relabel
  · letI := setStructure D
    exact Formula.realize_relabel

private theorem enc_sat_cons {n : ℕ} (φ : setLanguage.Formula (Fin (n+1))) (i : α) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (Fin.cons (w i) (w ∘ f)))
      (fun w => Satisfies D φ (Fin.cons (w i) (w ∘ f))) := by
  simpa only [Fin.comp_cons] using (enc_sat (E := E) (D := D) φ (Fin.cons i f))

private theorem enc_sat_cons₂ {n : ℕ} (φ : setLanguage.Formula (Fin (n+2))) (i j : α) (f : Fin n → α) :
    Enc E D (fun w => Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f))))
      (fun w => Satisfies D φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) := by
  simpa only [Fin.comp_cons] using (enc_sat_cons (E := E) (D := D) φ i (Fin.cons j f))

private theorem enc_transfer
    (e : letI := setStructure E; letI := setStructure D; M ↪ₑ[setLanguage] N)
    (h : Enc E D P Q) (w : α → M) : P w ↔ Q (e ∘ w) := by
  letI := setStructure E
  letI := setStructure D
  obtain ⟨φ, hφ, hφ'⟩ := h
  exact (hφ w).symm.trans ((e.map_formula φ w).symm.trans (hφ' _))

private theorem enc_sentence
    (e : letI := setStructure E; letI := setStructure D; M ↪ₑ[setLanguage] N)
    {p q : Prop} (h : Enc (α := Empty) E D (fun _ => p) (fun _ => q)) (hq : q) : p :=
  (enc_transfer e h Empty.elim).mpr hq

set_option maxHeartbeats 2000000 in
private theorem zf_transfer
    (e : letI := setStructure E; letI := setStructure D; M ↪ₑ[setLanguage] N)
    (h : ModelsZF D) : ModelsZF E := by
  rcases h with ⟨he, h0, hp, hu, hpow, hi, hf, hs, hr⟩
  refine ⟨enc_sentence e ?_ he, enc_sentence e ?_ h0, enc_sentence e ?_ hp,
    enc_sentence e ?_ hu, enc_sentence e ?_ hpow, enc_sentence e ?_ hi,
    enc_sentence e ?_ hf, ?_, ?_⟩
  · unfold Extensionality
    repeat' first | apply enc_eq | apply enc_mem | apply enc_iff | apply enc_imp | apply enc_all
  · unfold EmptySet IsEmptySet
    repeat' first | apply enc_mem | apply enc_not | apply enc_all | apply enc_ex
  · unfold Pairing IsPair
    repeat' first | apply enc_eq | apply enc_mem | apply enc_or | apply enc_iff | apply enc_all | apply enc_ex
  · unfold OMA.S_mo_82972.Union
    repeat' first | apply enc_mem | apply enc_and | apply enc_iff | apply enc_all | apply enc_ex
  · unfold PowerSet IsSubset
    repeat' first | apply enc_mem | apply enc_iff | apply enc_imp | apply enc_all | apply enc_ex
  · unfold Infinity IsInductive IsEmptySet IsSuccessor
    repeat' first | apply enc_eq | apply enc_mem | apply enc_not | apply enc_and | apply enc_or |
      apply enc_iff | apply enc_imp | apply enc_all | apply enc_ex
  · unfold Foundation
    repeat' first | apply enc_mem | apply enc_not | apply enc_and | apply enc_imp | apply enc_all | apply enc_ex
  · intro n φ v a
    refine (enc_transfer (α := Fin n ⊕ Unit) e (P := fun w =>
      ∃ b, ∀ x, E x b ↔ E x (w (.inr ())) ∧ Satisfies E φ (Fin.cons x (w ∘ Sum.inl)))
      (Q := fun w => ∃ b, ∀ x, D x b ↔ D x (w (.inr ())) ∧
        Satisfies D φ (Fin.cons x (w ∘ Sum.inl))) ?_ (Sum.elim v fun _ => a)).mpr ?_
    · repeat' first | apply enc_sat_cons | apply enc_mem | apply enc_and | apply enc_iff | apply enc_all | apply enc_ex
    · exact hs n φ (fun i => e (v i)) (e a)
  · intro n φ v a
    refine (enc_transfer (α := Fin n ⊕ Unit) e (P := fun w =>
      (∀ x, E x (w (.inr ())) → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y (w ∘ Sum.inl)))) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x (w (.inr ())) ∧ Satisfies E φ (Fin.cons x (Fin.cons y (w ∘ Sum.inl))))
      (Q := fun w =>
      (∀ x, D x (w (.inr ())) → ∃! y, Satisfies D φ (Fin.cons x (Fin.cons y (w ∘ Sum.inl)))) →
      ∃ b, ∀ y, D y b ↔ ∃ x, D x (w (.inr ())) ∧ Satisfies D φ (Fin.cons x (Fin.cons y (w ∘ Sum.inl))))
      ?_ (Sum.elim v fun _ => a)).mpr ?_
    · repeat' first | apply enc_sat_cons₂ | apply enc_mem | apply enc_unique | apply enc_and |
        apply enc_iff | apply enc_imp | apply enc_all | apply enc_ex
    · exact hr n φ (fun i => e (v i)) (e a)

set_option maxHeartbeats 2000000 in
private theorem total_transfer
    (e : letI := setStructure E; letI := setStructure D; M ↪ₑ[setLanguage] N)
    (h : ∀ a b, CardLE D a b ∨ CardLE D b a) : ∀ a b, CardLE E a b ∨ CardLE E b a := by
  refine enc_sentence e ?_ h
  unfold CardLE IsInjection IsFunctionOn Related IsOrderedPair IsPair
  repeat' first | apply enc_eq | apply enc_mem | apply enc_unique | apply enc_and | apply enc_or |
    apply enc_iff | apply enc_imp | apply enc_all | apply enc_ex

end Formulas

theorem OMA.solution : OMA.R_mo_82972_R1.H1 := by
  classical
  letI := setStructure (ZFSet.Mem : ZFSet.{0} → ZFSet.{0} → Prop)
  letI : Nonempty ZFSet.{0} := ⟨∅⟩
  obtain ⟨S, hS⟩ := exists_small_elementarySubstructure (L := setLanguage) (M := ZFSet.{0})
  letI : Small.{0} S := hS
  let s : S ≃ Shrink.{0} S := equivShrink S
  let E : Shrink.{0} S → Shrink.{0} S → Prop := fun x y => (s.symm x : ZFSet) ∈ (s.symm y : ZFSet)
  letI := setStructure E
  let k : Shrink.{0} S ≃[setLanguage] S :=
    { toEquiv := s.symm
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by intro n r w; cases r; rfl }
  let e := S.subtype.comp k.toElementaryEmbedding
  have hzf : ModelsZF E := zf_transfer e zf_large
  have htot : ∀ a b, CardLE E a b ∨ CardLE E b a := total_transfer e zf_total
  obtain ⟨a, _⟩ := hzf.2.1
  refine ⟨Shrink.{0} S, E, hzf, fun n => ?_⟩
  constructor
  · rintro ⟨A, hA, hmax⟩
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hmax a).choose.isLt
    by_contra h
    let i : Fin n := ⟨0, hn⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    exact (htot (A i) (A j)).elim (hA i j hij) (hA j i hij.symm)
  · rintro rfl
    exact ⟨fun _ => a, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      fun b => ⟨0, htot b a⟩⟩
