import OMAStatements.S_mo_475734
import Mathlib

namespace OMA_Helpers
open FirstOrder Cardinal OMA.S_mo_475734

theorem sat_equiv {A B : Type*} (E : A → A → Prop) (E' : B → B → Prop) (T : Lset.Theory)
    (f : A ≃ B) (h : ∀ x y, E x y ↔ E' (f x) (f y)) (hs : Sat E T) : Sat E' T := by
  letI := str E
  letI := str E'
  let g : Lset.Equiv A B :=
    { f with
      map_fun' := fun f _ => Empty.elim f
      map_rel' := fun r v => by
        cases r
        exact (h (v 0) (v 1)).symm }
  haveI : T.Model A := hs
  exact FirstOrder.Language.StrongHomClass.theory_model g

theorem code_of {A : Type*} (E : A → A → Prop) (T : Lset.Theory) (f : ℝ ≃ A)
    (hext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    (hwf : ∀ s : ℕ → A, ∃ n, ¬ E (s (n + 1)) (s n))
    (he : ∃ e : ℕ → A, (∀ n z, E z (e n) ↔ ∃ m < n, z = e m) ∧
      ∀ B : Set ℕ, ∃ r, ∀ z, E z r ↔ ∃ n ∈ B, z = e n)
    (hs : Sat E T) : Code T {p | E (f p.1) (f p.2)} := by
  refine ⟨?_, fun s => hwf (fun n => f (s n)), ?_, ?_⟩
  · intro x y h
    apply f.injective
    apply hext
    intro z
    simpa using h (f.symm z)
  · obtain ⟨e, h1, h2⟩ := he
    refine ⟨fun n => f.symm (e n), ?_, ?_⟩
    · intro n z
      simp [h1, Equiv.eq_symm_apply]
    · intro B
      obtain ⟨r, hr⟩ := h2 B
      refine ⟨f.symm r, fun z => ?_⟩
      simp [hr, Equiv.eq_symm_apply]
  · exact sat_equiv E _ T f.symm (by intro x y; simp) hs

theorem mem_num (n : ℕ) (z : ZFSet.{0}) : z ∈ num n ↔ ∃ m < n, z = num m := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
      · exact Or.inr ⟨m, h', h⟩
      · exact Or.inl h

theorem num_inj : Function.Injective num := by
  intro a b h
  rcases lt_trichotomy a b with h' | h' | h'
  · have := (mem_num b (num a)).2 ⟨a, h', rfl⟩
    rw [h] at this
    exact absurd this (ZFSet.mem_irrefl _)
  · exact h'
  · have := (mem_num a (num b)).2 ⟨b, h', rfl⟩
    rw [h] at this
    exact absurd this (ZFSet.mem_irrefl _)

theorem no_desc (s : ℕ → ZFSet.{0}) : ∃ n, s (n + 1) ∉ s n := by
  by_contra h
  push Not at h
  exact (wellFounded_iff_isEmpty_descending_chain.1 ZFSet.mem_wf).false ⟨s, h⟩

theorem big_ext {N : ZFSet.{0}} (hN : Big N) (x y : {x // x ∈ N})
    (h : ∀ z : {x // x ∈ N}, z.1 ∈ x.1 ↔ z.1 ∈ y.1) : x = y := by
  apply Subtype.ext
  ext z
  exact ⟨fun hz => (h ⟨z, hN.1 _ x.2 _ hz⟩).1 hz, fun hz => (h ⟨z, hN.1 _ y.2 _ hz⟩).2 hz⟩

theorem big_a {N : ZFSet.{0}} (hN : Big N) : ∃ a : Set ℕ → {x // x ∈ N},
    (∀ A z, z ∈ (a A).1 ↔ ∃ n ∈ A, z = num n) ∧ ∀ n, (a {m | m < n}).1 = num n := by
  choose a h1 h2 using hN.2
  refine ⟨fun A => ⟨a A, h1 A⟩, h2, fun n => ?_⟩
  ext z
  simp only [h2, mem_num, Set.mem_setOf_eq]

theorem code_big {N : ZFSet.{0}} (hN : Big N) (T : Lset.Theory)
    (hs : Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T) (f : ℝ ≃ {x // x ∈ N}) :
    Code T {p | (f p.1).1 ∈ (f p.2).1} := by
  obtain ⟨a, h1, h2⟩ := big_a hN
  refine code_of (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T f (big_ext hN)
    (fun s => no_desc fun n => (s n).1) ⟨fun n => a {m | m < n}, ?_, ?_⟩ hs
  · intro n z
    simp only [Subtype.ext_iff, h2, mem_num]
  · intro B
    refine ⟨a B, fun z => ?_⟩
    simp only [Subtype.ext_iff, h2, h1]

theorem card_L : Lset.card ≤ ℵ₀ := by
  haveI : ∀ n, Countable (Lset.Functions n) := fun n => (inferInstance : Countable Empty)
  haveI : ∀ n, Countable (Lset.Relations n) := fun n => by
    haveI : Subsingleton (MemRel n) := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
    exact (inferInstance : Countable (MemRel n))
  haveI : Countable Lset.Symbols := by
    unfold FirstOrder.Language.Symbols; infer_instance
  exact Cardinal.mk_le_aleph0

open FirstOrder.Language in
theorem ls {N : ZFSet.{0}} (hN : Big N) (T : Lset.Theory)
    (hs : Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T) : ∃ X, Code T X := by
  obtain ⟨a, h1, h2⟩ := big_a hN
  letI := str (fun x y : {x // x ∈ N} => x.1 ∈ y.1)
  have ainj : Function.Injective a := by
    intro A B h
    ext n
    have := h1 A (num n)
    rw [h, h1 B] at this
    simpa [num_inj.eq_iff] using this.symm
  have hc : #(Set ℕ) = 𝔠 := by simp
  have hle : Cardinal.lift.{1} (𝔠 : Cardinal.{0}) ≤ #{x // x ∈ N} := by
    have := Cardinal.mk_le_of_injective (α := ULift.{1} (Set ℕ)) (f := fun x => a x.down)
      (fun x y h => ULift.ext _ _ (ainj h))
    rwa [Cardinal.mk_uLift, hc] at this
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq Lset (Set.range a)
    (𝔠 : Cardinal.{0}) aleph0_le_continuum
    (by
      have := Cardinal.mk_range_le_lift (f := a)
      rw [hc] at this
      simpa using this)
    (by simpa using card_L.trans aleph0_le_continuum) (by simpa using hle)
  have hf : Nonempty (ℝ ≃ S) := by
    apply Cardinal.lift_mk_eq'.1
    rw [Cardinal.mk_real]
    simpa using hcard.symm
  obtain ⟨f⟩ := hf
  have haS : ∀ B, a B ∈ S := fun B => hS ⟨B, rfl⟩
  have hsS : Sat (fun x y : S => x.1.1 ∈ y.1.1) T := by
    have h3 : T.Model S := (S.elementarilyEquivalent.theory_model_iff).2 hs
    have h4 : (str (fun x y : S => x.1.1 ∈ y.1.1)) = (inferInstance : Lset.Structure S) := by
      ext n r v
      · exact Empty.elim r
      · cases r; rfl
    unfold Sat
    rw [h4]
    exact h3
  refine ⟨_, code_of (fun x y : S => x.1.1 ∈ y.1.1) T f ?_
    (fun s => no_desc fun n => (s n).1.1) ⟨fun n => ⟨a {m | m < n}, haS _⟩, ?_, ?_⟩ hsS⟩
  · intro x y h
    let R : Lset.Relations 2 := MemRel.mem
    let φ : Lset.Formula (Fin 2) :=
      BoundedFormula.all (n := 0)
        ((R.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))).iff
         (R.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))))
    have key := S.subtype.map_formula φ ![x, y]
    have hx : φ.Realize ![x, y] := by
      simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_rel₂]
      intro z
      exact h z
    have hy := key.2 hx
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_rel₂] at hy
    apply Subtype.ext
    apply big_ext hN
    intro z
    exact hy z
  · intro n z
    simp only [Subtype.ext_iff, h2, mem_num]
  · intro B
    refine ⟨⟨a B, haS B⟩, fun z => ?_⟩
    simp only [Subtype.ext_iff, h2, h1]

theorem collapse (T : Lset.Theory) (X : Set (ℝ × ℝ)) (hX : Code T X) :
    ∃ N : ZFSet.{0}, Big N ∧
        Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T ∧ (∃ π, Collapse X N π) ∧
        ∀ N' π', (∀ x ∈ N', ∀ y ∈ x, y ∈ N') → Collapse X N' π' → N' = N := by
  obtain ⟨hext, hd, ⟨e, he, hA⟩, hs⟩ := hX
  have wf : WellFounded (fun x y : ℝ => (x, y) ∈ X) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun s => ?_⟩
    obtain ⟨n, hn⟩ := hd s.1
    exact hn (s.2 n)
  let π : ℝ → ZFSet.{0} := wf.fix fun x ih =>
    ZFSet.range fun z : {z // (z, x) ∈ X} => ih z.1 z.2
  have hπ : ∀ x z, z ∈ π x ↔ ∃ w, (w, x) ∈ X ∧ π w = z := by
    intro x z
    have : π x = ZFSet.range fun z : {z // (z, x) ∈ X} => π z.1 := wf.fix_eq _ x
    rw [this]
    simp
  have inj : Function.Injective π := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      intro y h
      apply hext
      intro z
      constructor
      · intro hz
        have h1 := (hπ x (π z)).2 ⟨z, hz, rfl⟩
        rw [h, hπ] at h1
        obtain ⟨w, hw, h2⟩ := h1
        rwa [ih z hz h2.symm]
      · intro hz
        have h1 := (hπ y (π z)).2 ⟨z, hz, rfl⟩
        rw [← h, hπ] at h1
        obtain ⟨w, hw, h2⟩ := h1
        rwa [← ih w hw h2]
  have hmem : ∀ x y, (x, y) ∈ X ↔ π x ∈ π y := by
    intro x y
    rw [hπ]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨w, hw, h⟩ => inj h ▸ hw⟩
  have hN : ∀ y, y ∈ ZFSet.range π ↔ ∃ x, π x = y := by intro y; simp
  have hnum : ∀ n, π (e n) = num n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      ext z
      rw [hπ, mem_num]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨m, hm, rfl⟩ := (he n w).1 hw
        exact ⟨m, hm, ih m hm⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨e m, (he n _).2 ⟨m, hm, rfl⟩, ih m hm⟩
  refine ⟨ZFSet.range π, ⟨?_, ?_⟩, ?_, ⟨π, inj, hN, hmem⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨x, rfl⟩ := (hN x).1 hx
    obtain ⟨w, -, h⟩ := (hπ x y).1 hy
    exact (hN y).2 ⟨w, h⟩
  · intro A
    obtain ⟨r, hr⟩ := hA A
    refine ⟨π r, (hN _).2 ⟨r, rfl⟩, fun z => ?_⟩
    rw [hπ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (hr w).1 hw
      exact ⟨n, hn, hnum n⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨e n, (hr _).2 ⟨n, hn, rfl⟩, hnum n⟩
  · let f : ℝ ≃ {x // x ∈ ZFSet.range π} :=
      Equiv.ofBijective (fun x => ⟨π x, (hN _).2 ⟨x, rfl⟩⟩)
        ⟨fun x y h => inj (Subtype.ext_iff.1 h), fun y => by
          obtain ⟨x, hx⟩ := (hN y.1).1 y.2
          exact ⟨x, Subtype.ext hx⟩⟩
    exact sat_equiv _ _ T f hmem hs
  · rintro N' π' htr ⟨inj', hN', hm'⟩
    have heq : ∀ x, π' x = π x := by
      intro x
      induction x using wf.induction with
      | _ x ih =>
        ext z
        rw [hπ]
        constructor
        · intro hz
          obtain ⟨w, rfl⟩ := (hN' z).1 (htr _ ((hN' _).2 ⟨x, rfl⟩) z hz)
          have hw := (hm' w x).2 hz
          exact ⟨w, hw, (ih w hw).symm⟩
        · rintro ⟨w, hw, rfl⟩
          rw [← ih w hw]
          exact (hm' w x).1 hw
    ext y
    rw [hN', hN]
    simp only [heq]

end OMA_Helpers

open Cardinal OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_475734.main := by
  intro T
  refine ⟨⟨fun ⟨N, hN, hs⟩ => ls hN T hs, fun ⟨X, hX⟩ => ?_⟩, collapse T, ?_⟩
  · obtain ⟨N, h1, h2, -⟩ := collapse T X hX
    exact ⟨N, h1, h2⟩
  · intro N hN hs hc
    have hf : Nonempty (ℝ ≃ {x // x ∈ N}) := by
      apply Cardinal.lift_mk_eq'.1
      rw [Cardinal.mk_real, hc]
      simp
    obtain ⟨f⟩ := hf
    refine ⟨_, fun x => (f x).1, code_big hN T hs f, ?_, ?_, ?_⟩
    · exact Subtype.val_injective.comp f.injective
    · intro y
      constructor
      · intro hy
        exact ⟨f.symm ⟨y, hy⟩, by simp⟩
      · rintro ⟨x, rfl⟩
        exact (f x).2
    · intro x y
      rfl
