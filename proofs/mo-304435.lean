import OMAStatements.S_mo_304435
import Mathlib

open FirstOrder FirstOrder.Language Cardinal

namespace OMA_Helpers

def Fn : ℕ → Type
  | 2 => ℕ
  | _ => Empty

abbrev L : FirstOrder.Language.{0, 0} := ⟨Fn, fun _ => ℕ⟩
def U (i : ℕ) : L.Relations 1 := i
def E (i : ℕ) : L.Relations 2 := i
def F (i : ℕ) : L.Functions 2 := i

def stepS (i : ℕ) : L.Sentence :=
  ∀' ∀' ((U (i+2)).boundedFormula₁ (&0) ⟹ (U (i+2)).boundedFormula₁ (&1) ⟹
    ((∃' ((U (i+1)).boundedFormula₁ (&2) ⊓ ((F i).apply₂ (&0) (&2) =' &1))) ⊔
     (∃' ((U (i+1)).boundedFormula₁ (&2) ⊓ ((F i).apply₂ (&1) (&2) =' &0)))))

def stepB (i : ℕ) : L.Sentence :=
  ∀' ∀' ((U (i+2)).boundedFormula₁ (&0) ⟹ (U (i+2)).boundedFormula₁ (&1) ⟹
    (∀' ((U (i+1)).boundedFormula₁ (&2) ⟹
      ((E i).boundedFormula₂ (&0) (&2) ⇔ (E i).boundedFormula₂ (&1) (&2)))) ⟹ (&0 =' &1))

def top (n : ℕ) : L.Sentence :=
  ∀' ((U 0).boundedFormula₁ (&0) ⇔ (U (n+1)).boundedFormula₁ (&0))

def conj (s : ℕ → L.Sentence) : ℕ → L.Sentence
  | 0 => ⊤
  | n+1 => conj s n ⊓ s n

section
variable {A : Type} [L.Structure A]

def SU (A : Type) [L.Structure A] (i : ℕ) : Set A := {a | Language.Structure.RelMap (U i) ![a]}

theorem real_conj (s : ℕ → L.Sentence) (n : ℕ) : A ⊨ conj s n ↔ ∀ i < n, A ⊨ s i := by
  induction n with
  | zero => simp [conj, Sentence.Realize, Formula.Realize]
  | succ n ih =>
    have : A ⊨ conj s (n+1) ↔ A ⊨ conj s n ∧ A ⊨ s n := by
      simp [conj, Sentence.Realize, Formula.Realize]
    rw [this, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]

theorem real_top (n : ℕ) : A ⊨ top n ↔ SU A 0 = SU A (n+1) := by
  simp [top, Sentence.Realize, Formula.Realize, SU, Set.ext_iff, Fin.snoc]

theorem real_stepS (i : ℕ) : A ⊨ stepS i ↔ ∀ x ∈ SU A (i+2), ∀ y ∈ SU A (i+2),
    (∃ z ∈ SU A (i+1), Language.Structure.funMap (F i) ![x, z] = y) ∨
    (∃ z ∈ SU A (i+1), Language.Structure.funMap (F i) ![y, z] = x) := by
  simp [stepS, Sentence.Realize, Formula.Realize, SU, Fin.snoc]
  grind

theorem real_stepB (i : ℕ) : A ⊨ stepB i ↔ ∀ x ∈ SU A (i+2), ∀ y ∈ SU A (i+2),
    (∀ z ∈ SU A (i+1), (Language.Structure.RelMap (E i) ![x, z] ↔
      Language.Structure.RelMap (E i) ![y, z])) → x = y := by
  simp [stepB, Sentence.Realize, Formula.Realize, SU, Fin.snoc]
  grind
end

theorem upS {A : Type} (V W : Set A) (f : A → A → A) (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hV : #V ≤ μ) (h : ∀ x ∈ W, ∀ y ∈ W, (∃ z ∈ V, f x z = y) ∨ (∃ z ∈ V, f y z = x)) :
    #W ≤ Order.succ μ := by
  by_contra hc
  push Not at hc
  obtain ⟨S, hSW, hS⟩ := Cardinal.le_mk_iff_exists_subset.1 hc.le
  have key : W ⊆ Set.image2 f S V := by
    intro x hx
    by_contra hn
    have : S ⊆ f x '' V := by
      intro s hs
      rcases h x hx s (hSW hs) with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
      · exact ⟨z, hz, e⟩
      · exact (hn ⟨s, hs, z, hz, e⟩).elim
    have h1 := (Cardinal.mk_le_mk_of_subset this).trans (Cardinal.mk_image_le.trans hV)
    rw [hS] at h1
    exact absurd h1 (not_le.2 (Order.lt_succ μ))
  have h2 : #W ≤ #S * #V := by
    refine (Cardinal.mk_le_mk_of_subset key).trans ?_
    rw [← Set.image_uncurry_prod]
    refine Cardinal.mk_image_le.trans ?_
    rw [Cardinal.mk_setProd]
  have h3 : #S * #V ≤ Order.succ μ := by
    rw [hS]
    exact Cardinal.mul_le_of_le (hμ.trans (Order.le_succ μ)) le_rfl (hV.trans (Order.le_succ μ))
  exact absurd (h2.trans h3) (not_le.2 hc)

theorem upB {A : Type} (V W : Set A) (R : A → A → Prop) (μ : Cardinal.{0})
    (hV : #V ≤ μ) (h : ∀ x ∈ W, ∀ y ∈ W, (∀ z ∈ V, (R x z ↔ R y z)) → x = y) :
    #W ≤ 2 ^ μ := by
  have : #W ≤ #(Set V) := by
    refine Cardinal.mk_le_of_injective (f := fun x => {z : V | R x z}) ?_
    intro x y hxy
    refine Subtype.ext (h x x.2 y y.2 fun z hz => ?_)
    exact Set.ext_iff.1 hxy ⟨z, hz⟩
  rw [Cardinal.mk_set] at this
  exact this.trans (Cardinal.power_le_power_left two_ne_zero hV)

theorem exS {A : Type} (V W : Set A) (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hV : #V = μ) (hW : #W = Order.succ μ) : ∃ f : A → A → A,
    ∀ x ∈ W, ∀ y ∈ W, (∃ z ∈ V, f x z = y) ∨ (∃ z ∈ V, f y z = x) := by
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq W
  have seg : ∀ x : W, #{y : W | r y x ∨ y = x} ≤ #V := by
    intro x
    have h1 : #{y : W | r y x} ≤ μ := by
      have h2 := Ordinal.typein_lt_type r x
      rw [← hr, Cardinal.lt_ord, Ordinal.card_typein, hW] at h2
      exact Order.lt_succ_iff.1 h2
    have h3 : {y : W | r y x ∨ y = x} = insert x {y : W | r y x} := by
      ext y; simp [or_comm]
    rw [h3, hV]
    refine Cardinal.mk_insert_le.trans ?_
    exact Cardinal.add_le_of_le hμ h1 (Cardinal.one_le_aleph0.trans hμ)
  have g : ∀ x : A, ∃ g : A → A, ∀ hx : x ∈ W, ∀ y : W, (r y ⟨x, hx⟩ ∨ y = ⟨x, hx⟩) →
      ∃ z ∈ V, g z = y := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨e⟩ := seg ⟨x, hx⟩
      refine ⟨Function.extend (fun y => (e y : A)) (fun y => ((y : W) : A)) id, fun _ y hy => ?_⟩
      refine ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2, ?_⟩
      exact Function.Injective.extend_apply
        (f := fun y => (e y : A)) (Subtype.val_injective.comp e.injective) _ _ ⟨y, hy⟩
    · exact ⟨id, fun h => (hx h).elim⟩
  choose f hf using g
  refine ⟨f, fun x hx y hy => ?_⟩
  rcases trichotomous_of r (⟨x, hx⟩ : W) ⟨y, hy⟩ with h | h | h
  · exact Or.inr (hf y hy ⟨x, hx⟩ (Or.inl h))
  · exact Or.inr (hf y hy ⟨x, hx⟩ (Or.inr h))
  · exact Or.inl (hf x hx ⟨y, hy⟩ (Or.inl h))

theorem exB {A : Type} (V W : Set A) (hW : #W = 2 ^ #V) : ∃ R : A → A → Prop,
    ∀ x ∈ W, ∀ y ∈ W, (∀ z ∈ V, (R x z ↔ R y z)) → x = y := by
  rw [← Cardinal.mk_set] at hW
  obtain ⟨j⟩ := hW.le
  refine ⟨fun x z => ∃ hx : x ∈ W, ∃ hz : z ∈ V, (⟨z, hz⟩ : V) ∈ j ⟨x, hx⟩, fun x hx y hy h => ?_⟩
  have : j ⟨x, hx⟩ = j ⟨y, hy⟩ := by
    ext ⟨z, hz⟩
    simpa [hx, hy, hz] using h z hz
  exact congrArg Subtype.val (j.injective this)

theorem exSets (G : Cardinal.{0} → Cardinal.{0}) (hG : ∀ x, x ≤ G x) (κ : Cardinal.{0}) (n : ℕ) :
    ∃ (A : Type) (V : ℕ → Set A), ∀ i ≤ n, #(V i) = G^[i] κ := by
  have : ∀ i, ∃ S : Set (G^[n] κ).out, i ≤ n → #S = G^[i] κ := by
    intro i
    by_cases hi : i ≤ n
    · have h : G^[i] κ ≤ #(G^[n] κ).out := by
        rw [Cardinal.mk_out]
        exact Function.monotone_iterate_of_id_le hG hi κ
      obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.1 h
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose V hV using this
  exact ⟨_, V, hV⟩

abbrev str {A : Type} (n : ℕ) (V : ℕ → Set A) (f : ℕ → A → A → A) (R : ℕ → A → A → Prop) :
    L.Structure A where
  funMap := fun {k} => match k with
    | 2 => fun (i : ℕ) v => f i (v 0) (v 1)
    | 0 => fun e _ => Empty.elim e
    | 1 => fun e _ => Empty.elim e
    | _+3 => fun e _ => Empty.elim e
  RelMap := fun {k} => match k with
    | 1 => fun (i : ℕ) v => v 0 ∈ (Nat.casesOn i (V n) V : Set A)
    | 2 => fun (i : ℕ) v => R i (v 0) (v 1)
    | 0 => fun _ _ => False
    | _+3 => fun _ _ => False

theorem great (G : Cardinal.{0} → Cardinal.{0}) (hG : ∀ x, x ≤ G x) (s : ℕ → L.Sentence)
    (up : ∀ (A : Type) [L.Structure A] (i : ℕ) (μ : Cardinal.{0}), ℵ₀ ≤ μ → A ⊨ s i →
      #(SU A (i+1)) ≤ μ → #(SU A (i+2)) ≤ G μ)
    (ex : ∀ (A : Type) (n : ℕ) (V : ℕ → Set A), (∀ i < n, ℵ₀ ≤ #(V i) ∧ #(V (i+1)) = G #(V i)) →
      ∃ f R, ∀ i < n, @Sentence.Realize L A (str n V f R) (s i))
    (n : ℕ) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    IsGreatest (OMA.S_mo_304435.Sizes (U 0) (U 1) (top n ⊓ conj s n) κ) (G^[n] κ) := by
  have inf : ∀ i, ℵ₀ ≤ G^[i] κ := fun i => hκ.trans (Function.id_le_iterate_of_id_le hG i κ)
  constructor
  · obtain ⟨A, V, hV⟩ := exSets G hG κ n
    obtain ⟨f, R, h⟩ := ex A n V (fun i hi => by
      rw [hV i hi.le, hV (i+1) hi, Function.iterate_succ_apply']
      exact ⟨inf i, rfl⟩)
    letI := str n V f R
    refine ⟨A, str n V f R, ?_, ?_, ?_⟩
    · have : A ⊨ top n ∧ A ⊨ conj s n := ⟨(real_top n).2 rfl, (real_conj s n).2 h⟩
      simpa [Sentence.Realize, Formula.Realize] using this
    · exact hV 0 (Nat.zero_le n)
    · exact hV n le_rfl
  · rintro μ ⟨A, iA, hA, hQ, rfl⟩
    have hA' : A ⊨ top n ∧ A ⊨ conj s n := by
      simpa [Sentence.Realize, Formula.Realize] using hA
    have h2 := (real_conj s n).1 hA'.2
    have h3 : ∀ i ≤ n, #(SU A (i+1)) ≤ G^[i] κ := by
      intro i
      induction i with
      | zero => intro _; exact hQ.le
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply']
        exact up A i _ (inf i) (h2 i hi) (ih (by omega))
    have h4 := h3 n le_rfl
    rw [← (real_top n).1 hA'.1] at h4
    exact h4

theorem greatS (n : ℕ) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    IsGreatest (OMA.S_mo_304435.Sizes (U 0) (U 1) (top n ⊓ conj stepS n) κ)
      (Order.succ^[n] κ) := by
  refine great Order.succ Order.le_succ stepS ?_ ?_ n κ hκ
  · intro A _ i μ hμ h hV
    exact upS _ _ (fun x z => Language.Structure.funMap (F i) ![x, z]) μ hμ hV ((real_stepS i).1 h)
  · intro A n V h
    have : ∀ i, ∃ f : A → A → A, i < n → ∀ x ∈ V (i+1), ∀ y ∈ V (i+1),
        (∃ z ∈ V i, f x z = y) ∨ (∃ z ∈ V i, f y z = x) := by
      intro i
      by_cases hi : i < n
      · obtain ⟨f, hf⟩ := exS (V i) (V (i+1)) _ (h i hi).1 rfl (h i hi).2
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun x _ => x, fun h => (hi h).elim⟩
    choose f hf using this
    refine ⟨f, fun _ _ _ => False, fun i hi => ?_⟩
    letI := str n V f (fun _ _ _ => False)
    exact (real_stepS i).2 (hf i hi)

theorem greatB (n : ℕ) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    IsGreatest (OMA.S_mo_304435.Sizes (U 0) (U 1) (top n ⊓ conj stepB n) κ)
      ((fun μ => 2 ^ μ)^[n] κ) := by
  refine great (fun μ => 2 ^ μ) (fun x => (Cardinal.cantor x).le) stepB ?_ ?_ n κ hκ
  · intro A _ i μ hμ h hV
    exact upB _ _ (fun x z => Language.Structure.RelMap (E i) ![x, z]) μ hV ((real_stepB i).1 h)
  · intro A n V h
    have : ∀ i, ∃ R : A → A → Prop, i < n → ∀ x ∈ V (i+1), ∀ y ∈ V (i+1),
        (∀ z ∈ V i, (R x z ↔ R y z)) → x = y := by
      intro i
      by_cases hi : i < n
      · obtain ⟨f, hf⟩ := exB (V i) (V (i+1)) (h i hi).2
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun x _ => False, fun h => (hi h).elim⟩
    choose R hR using this
    refine ⟨fun _ x _ => x, R, fun i hi => ?_⟩
    letI := str n V (fun _ x _ => x) R
    exact (real_stepB i).2 (hR i hi)

theorem iter_inj (G : Cardinal.{0} → Cardinal.{0}) (hG : ∀ x, x < G x) (κ : Cardinal.{0})
    (m n : ℕ) (h : G^[m] κ = G^[n] κ) : m = n := by
  have : StrictMono (fun n => G^[n] κ) := strictMono_nat_of_lt_succ fun n => by
    simp only [Function.iterate_succ_apply']; exact hG _
  exact this.injective h

theorem gch (n : ℕ) (hn : 1 ≤ n) (κ : Cardinal.{0})
    (h : Order.succ^[n] κ = (fun μ => 2 ^ μ)^[n] κ) : 2 ^ κ = Order.succ κ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
  by_contra hne
  have h1 : Order.succ κ < 2 ^ κ :=
    lt_of_le_of_ne (Order.succ_le_of_lt (Cardinal.cantor κ)) (Ne.symm hne)
  have h2 : ∀ (m : ℕ) (a b : Cardinal.{0}), a < b →
      Order.succ^[m] a < (fun μ => 2 ^ μ)^[m] b := by
    intro m
    induction m with
    | zero => intro a b h; exact h
    | succ m ih =>
      intro a b h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih _ _ (lt_of_le_of_lt (Order.succ_le_of_lt h) (Cardinal.cantor b))
  exact absurd h (h2 m _ _ h1).ne

theorem tS (n : ℕ) (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) :
    OMA.S_mo_304435.twoCard (U 0) (U 1) (top n ⊓ conj stepS n) κ = Order.succ^[n] κ :=
  (greatS n κ h).csSup_eq

theorem tB (n : ℕ) (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) :
    OMA.S_mo_304435.twoCard (U 0) (U 1) (top n ⊓ conj stepB n) κ = (fun μ => 2 ^ μ)^[n] κ :=
  (greatB n κ h).csSup_eq

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_304435.main := by
  refine ⟨L, U 0, U 1, fun n => top n ⊓ conj stepS n, fun n => top n ⊓ conj stepB n,
    greatS, greatB, fun m n => ⟨fun h => ?_, ?_⟩, fun m n => ⟨fun h => ?_, ?_⟩,
    fun n hn => ⟨fun h κ hκ => ?_, fun h κ hκ => ?_⟩⟩
  · have := h ℵ₀ le_rfl
    exact iter_inj Order.succ Order.lt_succ ℵ₀ m n
      ((tS m _ le_rfl).symm.trans (this.trans (tS n _ le_rfl)))
  · rintro rfl κ _; rfl
  · have := h ℵ₀ le_rfl
    exact iter_inj (fun μ => 2 ^ μ) Cardinal.cantor ℵ₀ m n
      ((tB m _ le_rfl).symm.trans (this.trans (tB n _ le_rfl)))
  · rintro rfl κ _; rfl
  · exact gch n hn κ ((tS n _ hκ).symm.trans ((h κ hκ).trans (tB n _ hκ)))
  · refine (tS n κ hκ).trans (Eq.trans ?_ (tB n κ hκ).symm)
    have : ∀ n, ℵ₀ ≤ Order.succ^[n] κ ∧ Order.succ^[n] κ = (fun μ => 2 ^ μ)^[n] κ := by
      intro n
      induction n with
      | zero => exact ⟨hκ, rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
        exact ⟨ih.1.trans (Order.le_succ _), (h _ ih.1).symm⟩
    exact (this n).2
