import OMAStatements.S_mo_447749
import Mathlib

namespace OMA_Helpers

open FirstOrder Cardinal OMA.S_mo_447749

abbrev rm : LSet.Relations 2 := MemRel.mem

def basicS : LSet.Sentence :=
  (∀' ∀' ((∀' ((rm.boundedFormula₂ (&2) (&0)) ⇔ (rm.boundedFormula₂ (&2) (&1)))) ⟹
      ((&0 : LSet.Term (Empty ⊕ Fin 2)) =' &1))) ⊓
  ((∃' ∀' ∼(rm.boundedFormula₂ (&1) (&0))) ⊓
  (∀' ∀' ∃' ∀' ((rm.boundedFormula₂ (&3) (&2)) ⇔
      ((rm.boundedFormula₂ (&3) (&0)) ⊔ ((&3 : LSet.Term (Empty ⊕ Fin 4)) =' &1)))))

theorem basicS_iff (M : Type*) [LSet.Structure M] : M ⊨ basicS ↔ Basic M := by
  simp [basicS, Basic, Mem, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_rel₂, Fin.snoc]

def IsNum (M : Type*) [LSet.Structure M] (c : ℕ → M) : Prop :=
  (∀ z, ¬ Mem z (c 0)) ∧ ∀ k u, Mem u (c (k+1)) ↔ Mem u (c k) ∨ u = c k

def Codes (M : Type*) [LSet.Structure M] (A : Set ℕ) : Prop :=
  ∃ (c : ℕ → M) (x : M), IsNum M c ∧ ∀ k, Mem (c k) x ↔ k ∈ A

theorem exists_num {M : Type*} [LSet.Structure M] (h : Basic M) : ∃ c, IsNum M c := by
  obtain ⟨-, ⟨e, he⟩, h3⟩ := h
  choose f hf using h3
  exact ⟨fun n => Nat.rec e (fun _ x => f x x) n, he, fun k u => hf _ _ u⟩

theorem num_unique {M : Type*} [LSet.Structure M] (h : Basic M) {c d : ℕ → M}
    (hc : IsNum M c) (hd : IsNum M d) : c = d := by
  funext n
  induction n with
  | zero => exact h.1 _ _ fun z => iff_of_false (hc.1 z) (hd.1 z)
  | succ n ih => exact h.1 _ _ fun z => by rw [hc.2, hd.2, ih]

theorem num_mem {M : Type*} [LSet.Structure M] {c : ℕ → M}
    (hc : IsNum M c) (n : ℕ) (u : M) : Mem u (c n) ↔ ∃ j < n, u = c j := by
  induction n with
  | zero => simpa using hc.1 u
  | succ n ih =>
    rw [hc.2, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr rfl

theorem num_irrefl {M : Type*} [LSet.Structure M] {c : ℕ → M}
    (hc : IsNum M c) (n : ℕ) : ¬ Mem (c n) (c n) := by
  induction n with
  | zero => exact hc.1 _
  | succ n ih =>
    intro h
    obtain ⟨j, hj, e⟩ := (num_mem hc _ _).1 h
    have h1 : Mem (c n) (c j) := by rw [← e]; exact (hc.2 _ _).2 (Or.inr rfl)
    obtain ⟨i, hi, e'⟩ := (num_mem hc _ _).1 h1
    exact ih ((num_mem hc _ _).2 ⟨i, by omega, e'⟩)

theorem num_inj {M : Type*} [LSet.Structure M] {c : ℕ → M}
    (hc : IsNum M c) : Function.Injective c := by
  intro i j e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact num_irrefl hc j ((num_mem hc _ _).2 ⟨i, h, e.symm⟩)
  · exact num_irrefl hc i ((num_mem hc _ _).2 ⟨j, h, e⟩)

theorem exists_fin {M : Type*} [LSet.Structure M] (h : Basic M) {c : ℕ → M}
    (hc : IsNum M c) (A : Set ℕ) (n : ℕ) : ∃ x, ∀ k, Mem (c k) x ↔ k ∈ A ∧ k < n := by
  induction n with
  | zero => exact ⟨c 0, fun k => by simpa using hc.1 _⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hn : n ∈ A
    · obtain ⟨z, hz⟩ := h.2.2 x (c n)
      refine ⟨z, fun k => ?_⟩
      rw [hz, hx, (num_inj hc).eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, by omega⟩
        · exact ⟨hn, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases e : k = n
        · exact Or.inr e
        · exact Or.inl ⟨h1, by omega⟩
    · refine ⟨x, fun k => ?_⟩
      rw [hx]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        have : k ≠ n := fun e => hn (e ▸ h1)
        exact ⟨h1, by omega⟩

theorem card_le : LSet.card ≤ ℵ₀ := by
  have h1 : ∀ l, Countable (LSet.Functions l) := fun l =>
    inferInstanceAs (Countable Empty)
  have h2 : ∀ l, Countable (LSet.Relations l) := fun l => by
    have : Subsingleton (LSet.Relations l) := ⟨fun a b => by
      change MemRel l at a b
      cases a; cases b; rfl⟩
    infer_instance
  have : Countable LSet.Symbols := by
    unfold Language.Symbols; infer_instance
  exact Cardinal.mk_le_aleph0

theorem mem_ultra {V : Type} [LSet.Structure V] (u : Ultrafilter ℕ) (f g : ℕ → V) :
    Mem (M := (u : Filter ℕ).Product (fun _ => V)) (Quotient.mk _ f) (Quotient.mk _ g) ↔
      ∀ᶠ n in (u : Filter ℕ), Mem (f n) (g n) := by
  have h := Language.relMap_quotient_mk' (L := LSet) (s := (u : Filter ℕ).productSetoid fun _ => V)
    (ps := Language.Ultraproduct.setoidPrestructure (fun _ => V) u) rm ![f, g]
  have e1 : (fun i => (Quotient.mk ((u : Filter ℕ).productSetoid fun _ => V) (![f, g] i))) =
      ![Quotient.mk _ f, Quotient.mk _ g] := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h
  refine Iff.trans h (Filter.eventually_congr (Filter.Eventually.of_forall fun n => ?_))
  have e2 : (fun i => (![f, g] : Fin 2 → ℕ → V) i n) = ![f n, g n] := by
    funext i; fin_cases i <;> rfl
  exact iff_of_eq (congrArg (Language.Structure.RelMap rm) e2)

theorem key (V : Type) [LSet.Structure V] [Nonempty V] (h : Basic V) (A : Set ℕ) :
    ∃ (N : Type) (_ : LSet.Structure N) (_ : Nonempty N), Countable N ∧ IllFounded N ∧ Codes N A ∧
      Basic N ∧ ∀ σ : LSet.Sentence, N ⊨ σ ↔ V ⊨ σ := by
  obtain ⟨c, hc⟩ := exists_num h
  choose x hx using exists_fin h hc A
  let u : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  let P := (u : Filter ℕ).Product (fun _ => V)
  let q : (ℕ → V) → P := fun f => Quotient.mk _ f
  have hq : ∀ f g, Mem (q f) (q g) ↔ ∀ᶠ n in (u : Filter ℕ), Mem (f n) (g n) := mem_ultra u
  have hPV : ∀ σ : LSet.Sentence, P ⊨ σ ↔ V ⊨ σ := fun σ => by
    rw [Language.Ultraproduct.sentence_realize]; simp
  let d : ℕ → P := fun k => q fun _ => c k
  have hd : IsNum P d := by
    constructor
    · intro z
      induction z using Quotient.inductionOn with | _ f => ?_
      intro hz
      obtain ⟨n, hn⟩ := ((hq f _).1 hz).exists
      exact hc.1 _ hn
    · intro k z
      induction z using Quotient.inductionOn with | _ f => ?_
      refine (hq f _).trans ?_
      simp only [hc.2]
      rw [Ultrafilter.eventually_or]
      exact or_congr (hq f _).symm (Quotient.eq (r := (u : Filter ℕ).productSetoid fun _ => V)).symm
  let y : P := q x
  have hy : ∀ k, Mem (d k) y ↔ k ∈ A := by
    intro k
    refine (hq _ _).trans ?_
    simp only [hx]
    constructor
    · intro h; exact h.exists.choose_spec.1
    · intro hk
      exact ((Filter.eventually_gt_atTop k).filter_mono hu).mono fun n hn => ⟨hk, hn⟩
  let s : ℕ → P := fun j => q fun n => c (n - j)
  have hs : ∀ j, Mem (s (j+1)) (s j) := by
    intro j
    refine (hq _ _).2 (((Filter.eventually_gt_atTop j).filter_mono hu).mono fun n hn => ?_)
    exact (num_mem hc _ _).2 ⟨n - (j+1), by omega, rfl⟩
  have hinf : Infinite P := Infinite.of_injective d (num_inj hd)
  obtain ⟨S, hS, hcard⟩ := Language.exists_elementarySubstructure_card_eq (L := LSet) (M := P)
    (Set.range d ∪ Set.range s ∪ {y}) (ℵ₀ : Cardinal.{0}) le_rfl
    (by simp only [Cardinal.lift_id]; exact Set.Countable.le_aleph0
          (((Set.countable_range d).union (Set.countable_range s)).union (Set.countable_singleton y)))
    (by simpa using card_le) (by simp)
  have hSm : ∀ a b : S, Mem a b ↔ Mem (a : P) (b : P) := by
    intro a b
    have h := S.subtype.map_rel rm ![a, b]
    have e : (S.subtype ∘ ![a, b]) = ![(a : P), (b : P)] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h.symm
  have hSV : ∀ σ : LSet.Sentence, S ⊨ σ ↔ V ⊨ σ := fun σ =>
    (Language.ElementarilyEquivalent.realize_sentence S.elementarilyEquivalent σ).trans (hPV σ)
  have hdS : ∀ k, d k ∈ S := fun k => hS (Or.inl (Or.inl ⟨k, rfl⟩))
  have hsS : ∀ k, s k ∈ S := fun k => hS (Or.inl (Or.inr ⟨k, rfl⟩))
  have hyS : y ∈ S := hS (Or.inr rfl)
  refine ⟨S, inferInstance, ⟨⟨y, hyS⟩⟩, ?_, ⟨fun k => ⟨s k, hsS k⟩, fun k => (hSm _ _).2 (hs k)⟩,
    ⟨fun k => ⟨d k, hdS k⟩, ⟨y, hyS⟩, ⟨?_, ?_⟩, fun k => (hSm _ _).trans (hy k)⟩, ?_, hSV⟩
  · rw [← Cardinal.mk_le_aleph0_iff]; simpa using hcard.le
  · intro z hz; exact hd.1 _ ((hSm _ _).1 hz)
  · intro k z
    rw [hSm, hSm, Subtype.ext_iff]; exact hd.2 k z
  · rw [← basicS_iff, hSV, basicS_iff]; exact h

theorem codes_iso {M N : Type} [LSet.Structure M] [LSet.Structure N] (e : M ≃[LSet] N) {A : Set ℕ}
    (h : Codes M A) : Codes N A := by
  have he : ∀ a b, Mem (e a) (e b) ↔ Mem a b := by
    intro a b
    have h := e.map_rel rm ![a, b]
    have e1 : (e ∘ ![a, b]) = ![e a, e b] := by
      funext i; fin_cases i <;> rfl
    rw [e1] at h
    exact h
  obtain ⟨c, x, ⟨h0, h1⟩, h2⟩ := h
  refine ⟨fun k => e (c k), e x, ⟨fun z => ?_, fun k z => ?_⟩, fun k => (he _ _).trans (h2 k)⟩
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [he]; exact h0 z
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [he, he, e.injective.eq_iff]; exact h1 k z

theorem codes_countable {M : Type} [LSet.Structure M] [Countable M] (h : Basic M) :
    {A | Codes M A}.Countable := by
  obtain ⟨c, hc⟩ := exists_num h
  refine (Set.countable_range fun x : M => {k | Mem (c k) x}).mono ?_
  rintro A ⟨d, x, hd, hx⟩
  obtain rfl := num_unique h hc hd
  exact ⟨x, Set.ext hx⟩

theorem fam {T : LSet.Theory} (U : Set ℕ → Language.Theory.ModelType.{0, 0, 0} T)
    (h1 : ∀ A, Countable (U A)) (h2 : ∀ A, Basic (U A)) (h3 : ∀ A, Codes (U A) A) :
    ∃ g : Set ℕ → Set ℕ, ∀ A B, A ≠ B → IsEmpty (U (g A) ≃[LSet] U (g B)) := by
  let r : Setoid (Set ℕ) := ⟨fun A B => Nonempty (U A ≃[LSet] U B),
    fun A => ⟨Language.Equiv.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩
  have hf : ∀ q : Quotient r, ∃ f : Set ℕ → ℕ, Set.InjOn f {A | Codes (U q.out) A} := fun q =>
    Set.countable_iff_exists_injOn.1 (codes_countable (h2 _))
  choose f hf using hf
  have hcode : ∀ A : Set ℕ, Codes (U (Quotient.mk r A).out) A := fun A => by
    obtain ⟨e⟩ : Nonempty (U (Quotient.mk r A).out ≃[LSet] U A) := Quotient.mk_out (s := r) A
    exact codes_iso e.symm (h3 A)
  have hinj : Function.Injective fun A : Set ℕ => (Quotient.mk r A, f (Quotient.mk r A) A) := by
    intro A B hAB
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hAB
    simp only at e1 e2
    rw [← e1] at e2
    exact hf _ (hcode A) (by have := hcode B; rw [← e1] at this; exact this) e2
  have hle := Cardinal.mk_le_of_injective hinj
  have hQ : #(Set ℕ) ≤ #(Quotient r) := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : ℵ₀ < #(Set ℕ) := by rw [Cardinal.mk_set_nat]; exact Cardinal.aleph0_lt_continuum
    have := Cardinal.mul_lt_of_lt h0.le hlt h0
    rw [Cardinal.mk_prod] at hle
    simp only [Cardinal.lift_id, Cardinal.mk_nat] at hle
    exact absurd hle (not_le.2 this)
  obtain ⟨g⟩ := hQ
  refine ⟨fun A => (g A).out, fun A B hAB => ⟨fun e => hAB (g.injective ?_)⟩⟩
  rw [← Quotient.out_eq (g A), ← Quotient.out_eq (g B)]
  exact Quotient.sound (s := r) ⟨e⟩

theorem many (V : Type) [LSet.Structure V] [Nonempty V] (h : Basic V) (T : LSet.Theory)
    (hT : V ⊨ T) : ∃ U : Set ℕ → Language.Theory.ModelType.{0, 0, 0} T,
      (∀ A, Countable (U A) ∧ IllFounded (U A) ∧ ∀ σ : LSet.Sentence, U A ⊨ σ ↔ V ⊨ σ) ∧
        ∀ A B, A ≠ B → IsEmpty (U A ≃[LSet] U B) := by
  have : ∀ A : Set ℕ, ∃ N : Language.Theory.ModelType.{0, 0, 0} T, Countable N ∧ IllFounded N ∧
      Codes N A ∧ Basic N ∧ ∀ σ : LSet.Sentence, N ⊨ σ ↔ V ⊨ σ := by
    intro A
    obtain ⟨N, i1, i2, h1, h2, h3, h4, h5⟩ := key V h A
    have : N ⊨ T := ⟨fun φ hφ => (h5 φ).2 (hT.realize_of_mem φ hφ)⟩
    exact ⟨Language.Theory.ModelType.of T N, h1, h2, h3, h4, h5⟩
  choose U h1 h2 h3 h4 h5 using this
  obtain ⟨g, hg⟩ := fam U h1 h4 h3
  exact ⟨fun A => U (g A), fun A => ⟨h1 _, h2 _, h5 _⟩, hg⟩

end OMA_Helpers

open FirstOrder Cardinal OMA.S_mo_447749 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_447749.main := by
  constructor
  · rintro T ⟨M⟩ hT
    have hM : Basic M := hT M M.is_model
    constructor
    · intro κ hκ
      obtain ⟨c, hc⟩ := exists_num hM
      exact Language.Theory.exists_model_card_eq ⟨M, Infinite.of_injective c (num_inj hc)⟩ κ hκ
        (by simpa using card_le.trans hκ)
    · obtain ⟨U, h1, h2⟩ := many M hM T M.is_model
      exact ⟨U, fun A => ⟨(h1 A).1, (h1 A).2.1⟩, h2⟩
  · intro V _ _ hV
    obtain ⟨M⟩ := Language.Theory.Model.isSatisfiable (T := LSet.completeTheory V) V
    have hMV : ∀ σ : LSet.Sentence, M ⊨ σ ↔ V ⊨ σ := fun σ =>
      Language.realize_iff_of_model_completeTheory V M σ
    have hM : Basic M := by rw [← basicS_iff, hMV, basicS_iff]; exact hV
    obtain ⟨U, h1, h2⟩ := many M hM ∅ inferInstance
    exact ⟨U, fun A => ⟨(h1 A).1, (h1 A).2.1, fun σ => ((h1 A).2.2 σ).trans (hMV σ)⟩, h2⟩
