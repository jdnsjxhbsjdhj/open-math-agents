import OMAStatements.S_mo_429837

/-!
Source: https://mathoverflow.net/questions/429837
Credit: @Kay0k1

The complete extensions form a closed set by compactness, and all have countable models by
Loewenheim-Skolem. The rest is a pigeonhole argument on ω₁.
-/

namespace OMA.S_mo_429837

open FirstOrder Cardinal

variable {L : FirstOrder.Language.{0, 0}}

lemma sat_iff {T : L.Theory} (A : CModel T) (φ : L.Sentence) :
    Sat (Quotient.mk (isoSetoid T) A) φ ↔ @FirstOrder.Language.Sentence.Realize L A.dom A.str φ := by
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨f⟩ : Nonempty (@FirstOrder.Language.Equiv L B.dom A.dom B.str A.str) := Quotient.exact hB
    let _ := A.str
    let _ := B.str
    exact (Language.StrongHomClass.realize_sentence f φ).1 h
  · exact fun h => ⟨A, rfl, h⟩

lemma th_mk {T : L.Theory} (A : CModel T) :
    Th (Quotient.mk (isoSetoid T) A) = @FirstOrder.Language.completeTheory L A.dom A.str := by
  ext φ
  exact sat_iff A φ

lemma th_comp {T : L.Theory} (m : Iso T) : Th m ∈ Comp T := by
  induction m using Quotient.inductionOn with
  | h A =>
    rw [th_mk]
    let _ := A.str
    have := A.ne
    have := A.mod
    exact ⟨fun φ hφ => Language.Theory.realize_sentence_of_mem T hφ,
      Language.completeTheory.isMaximal L A.dom⟩

lemma max_eq {S S' : L.Theory} (h : S.IsMaximal) (h' : S'.IsMaximal) (hs : S ⊆ S') : S = S' := by
  refine Set.Subset.antisymm hs fun φ hφ => ?_
  rcases h.2 φ with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨M⟩ := h'.1
    have a1 := Language.Theory.realize_sentence_of_mem (M := M) S' hφ
    have a2 := Language.Theory.realize_sentence_of_mem (M := M) S' (hs h1)
    rw [Language.Sentence.realize_not] at a2
    exact a2 a1

/-- a countable structure is isomorphic to one on a subset of ω -/
lemma copy {T : L.Theory} (N : Type) [L.Structure N] [Countable N] [Nonempty N] (hN : N ⊨ T) :
    ∃ A : CModel T, Nonempty (@FirstOrder.Language.Equiv L N A.dom _ A.str) := by
  obtain ⟨f, hf⟩ := exists_injective_nat N
  let e : N ≃ Set.range f := Equiv.ofInjective f hf
  let _ : L.Structure (Set.range f) := e.inducedStructure
  let g : N ≃[L] Set.range f := e.inducedStructureEquiv
  refine ⟨⟨Set.range f, inferInstance, inferInstance, ?_⟩, ⟨g⟩⟩
  exact (Language.Theory.model_iff T).2 fun φ hφ =>
    (Language.StrongHomClass.realize_sentence g φ).1 (Language.Theory.realize_sentence_of_mem T hφ)

lemma th_surj (hL : L.card ≤ ℵ₀) {T S : L.Theory} (hS : S ∈ Comp T) : ∃ m : Iso T, Th m = S := by
  obtain ⟨M⟩ := hS.2.1
  have key : ∃ (N : Type) (_ : L.Structure N), Countable N ∧ Nonempty N ∧ N ⊨ S := by
    rcases le_or_gt #M ℵ₀ with h | h
    · exact ⟨M, inferInstance, Cardinal.mk_le_aleph0_iff.1 h, inferInstance, inferInstance⟩
    · obtain ⟨N, -, hN⟩ := Language.exists_elementarySubstructure_card_eq L (M := M) ∅ Cardinal.aleph0.{0} le_rfl
        (by simp) (by simpa using hL) (by simpa using h.le)
      have hc : #N = ℵ₀ := by simpa using hN
      exact ⟨N, inferInstance, Cardinal.mk_le_aleph0_iff.1 hc.le, inferInstance, inferInstance⟩
  obtain ⟨N, _, _, _, hNS⟩ := key
  obtain ⟨A, ⟨g⟩⟩ := copy (T := T) N (Language.Theory.Model.mono hNS hS.1)
  refine ⟨Quotient.mk _ A, ?_⟩
  refine (max_eq hS.2 (th_comp _).2 fun φ hφ => ?_).symm
  let _ := A.str
  exact (sat_iff A φ).2 ((Language.StrongHomClass.realize_sentence g φ).1
    (Language.Theory.realize_sentence_of_mem S hφ))

/-- models of a complete extension, as models of T -/
def up {T S : L.Theory} (h : T ⊆ S) (A : CModel S) : CModel T :=
  ⟨A.dom, A.str, A.ne, by
    let _ := A.str
    exact Language.Theory.Model.mono A.mod h⟩

def incl {T S : L.Theory} (h : T ⊆ S) : Iso S → Iso T :=
  Quotient.map' (s₁ := isoSetoid S) (s₂ := isoSetoid T) (up h) fun _ _ hAB => hAB

lemma incl_inj {T S : L.Theory} (h : T ⊆ S) : Function.Injective (incl h) := by
  intro a b hab
  induction a using Quotient.inductionOn with | h A
  induction b using Quotient.inductionOn with | h B
  exact Quotient.sound (Quotient.exact hab : (isoSetoid T).r (up h A) (up h B))

lemma th_incl {T S : L.Theory} (h : S ∈ Comp T) (m : Iso S) : Th (incl h.1 m) = S := by
  induction m using Quotient.inductionOn with
  | h A =>
    refine (max_eq h.2 (th_comp _).2 fun φ hφ => ?_).symm
    let _ := A.str
    have := A.mod
    exact (sat_iff (up h.1 A) φ).2
      (show @Language.Sentence.Realize L A.dom A.str φ from Language.Theory.realize_sentence_of_mem S hφ)

lemma incl_surj {T S : L.Theory} (h : S ∈ Comp T) (m : Iso T) (hm : Th m = S) :
    ∃ m', incl h.1 m' = m := by
  induction m using Quotient.inductionOn with
  | h A =>
    let _ := A.str
    have hmod : A.dom ⊨ S := by
      rw [Language.Theory.model_iff]
      intro φ hφ
      rw [← hm] at hφ
      exact (sat_iff A φ).1 hφ
    exact ⟨Quotient.mk (isoSetoid S) ⟨A.dom, A.str, A.ne, hmod⟩, rfl⟩

lemma same_iff {T S : L.Theory} (h : S ∈ Comp T) (m : Iso T) (m' : Iso S) :
    Same m m' ↔ incl h.1 m' = m := by
  constructor
  · rintro ⟨A, B, rfl, rfl, hAB⟩
    exact (Quotient.sound (s := isoSetoid T) (a := A) (b := up h.1 B) hAB).symm
  · rintro rfl
    induction m' using Quotient.inductionOn with
    | h B => exact ⟨up h.1 B, B, rfl, rfl, (isoSetoid S).refl B⟩

noncomputable def fib {T S : L.Theory} (h : S ∈ Comp T) : Iso S ≃ {m : Iso T | Th m = S} :=
  Equiv.ofBijective (fun m => ⟨incl h.1 m, th_incl h m⟩)
    ⟨fun _ _ hab => incl_inj h.1 (congrArg Subtype.val hab), fun ⟨m, hm⟩ => by
      obtain ⟨m', h'⟩ := incl_surj h m hm
      exact ⟨m', Subtype.ext h'⟩⟩

/-! ### The space of complete extensions -/

lemma comp_closed (T : L.Theory) :
    IsClosed {x : L.Sentence → Bool | {φ | x φ = true} ∈ Comp T} := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have key : ∀ F : Finset L.Sentence, ∃ y : L.Sentence → Bool, {φ | y φ = true} ∈ Comp T ∧
      ∀ φ ∈ F, y φ = x φ := by
    intro F
    have ho : IsOpen {y : L.Sentence → Bool | ∀ φ ∈ F, y φ = x φ} := by
      have : {y : L.Sentence → Bool | ∀ φ ∈ F, y φ = x φ} =
          ⋂ φ ∈ F, (fun y : L.Sentence → Bool => y φ) ⁻¹' {x φ} := by ext y; simp
      rw [this]
      exact isOpen_biInter_finset fun φ _ => (isOpen_discrete _).preimage (continuous_apply φ)
    obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 hx _ ho fun φ _ => rfl
    exact ⟨y, h2, h1⟩
  refine ⟨fun φ hφ => ?_, ?_, fun φ => ?_⟩
  · obtain ⟨y, h1, h2⟩ := key {φ}
    have h3 : y φ = true := h1.1 hφ
    show x φ = true
    rw [← h2 φ (by simp), h3]
  · rw [Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    obtain ⟨y, h1, h2⟩ := key F
    refine h1.2.1.mono fun φ hφ => ?_
    show y φ = true
    rw [h2 φ hφ]
    exact hF hφ
  · obtain ⟨y, h1, h2⟩ := key {φ, ∼φ}
    rcases h1.2.2 φ with h | h
    · left
      show x φ = true
      rw [← h2 φ (by simp)]; exact h
    · right
      show x (∼φ) = true
      rw [← h2 (∼φ) (by simp)]; exact h

lemma countable_sentence (hL : L.card ≤ ℵ₀) : Countable L.Sentence := by
  have h1 : #(Σ n, L.BoundedFormula Empty n) ≤ ℵ₀ := by
    refine Language.BoundedFormula.card_le.trans ?_
    simpa using hL
  have h2 : Countable (Σ n, L.BoundedFormula Empty n) := Cardinal.mk_le_aleph0_iff.1 h1
  exact Function.Injective.countable (f := fun φ : L.Sentence =>
    (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n)) fun a b h => by simpa using h

lemma dich (hL : L.card ≤ ℵ₀) (T : L.Theory) :
    (Comp T).Countable ∨ ∃ f : (ℕ → Bool) → L.Theory, Function.Injective f ∧
        (∀ x, f x ∈ Comp T) ∧ ∀ φ, IsClopen {x | φ ∈ f x} := by
  classical
  have := countable_sentence hL
  have : PolishSpace Bool := inferInstance
  have : PolishSpace (L.Sentence → Bool) := inferInstance
  let dec : (L.Sentence → Bool) → L.Theory := fun x => {φ | x φ = true}
  have hdec : Function.Injective dec := fun x y h => by
    funext φ
    have h1 : x φ = true ↔ y φ = true := Set.ext_iff.1 h φ
    exact Bool.eq_iff_iff.2 h1
  by_cases hc : {x : L.Sentence → Bool | dec x ∈ Comp T}.Countable
  · left
    refine (hc.image dec).mono fun S hS => ?_
    refine ⟨fun φ => decide (φ ∈ S), ?_, ?_⟩
    · show dec _ ∈ Comp T
      have : dec (fun φ => decide (φ ∈ S)) = S := by ext φ; simp [dec]
      rwa [this]
    · ext φ; simp [dec]
  · right
    obtain ⟨f, h1, h2, h3⟩ := (comp_closed T).exists_nat_bool_injection_of_not_countable hc
    refine ⟨fun x => dec (f x), hdec.comp h3, fun x => h1 ⟨x, rfl⟩, fun φ => ?_⟩
    exact (isClopen_discrete {true}).preimage ((continuous_apply φ).comp h2)

/-! ### Pigeonhole -/

lemma om_card : #Om = ℵ₁ := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

lemma om_type : Ordinal.type (fun a b : Om => a < b) = Ordinal.omega 1 := Ordinal.type_toType _

/-- an uncountable subset of ω₁ is the range of a strictly increasing map -/
lemma enum (U : Set Om) (hU : ¬ U.Countable) : ∃ j : Om → Om, StrictMono j ∧ Set.range j = U := by
  have h1 : Ordinal.type (fun a b : U => a < b) ≤ Ordinal.omega 1 := by
    refine le_of_le_of_eq (Ordinal.type_le_iff'.2 ?_) om_type
    exact ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩
  have h2 : Ordinal.omega 1 ≤ Ordinal.type (fun a b : U => a < b) := by
    refine le_of_eq_of_le (Cardinal.ord_aleph 1).symm (Cardinal.ord_le.2 ?_)
    rw [Ordinal.card_type, ← Cardinal.succ_aleph0, Order.succ_le_iff]
    by_contra h
    exact hU (Cardinal.mk_le_aleph0_iff.1 (not_lt.1 h))
  have h3 : Ordinal.type (fun a b : Om => a < b) = Ordinal.type (fun a b : U => a < b) :=
    om_type.trans (le_antisymm h2 h1)
  obtain ⟨f⟩ := Ordinal.type_eq.1 h3
  refine ⟨fun a => (f a).1, fun a b hab => f.map_rel_iff.2 hab, ?_⟩
  ext x
  constructor
  · rintro ⟨a, rfl⟩; exact (f a).2
  · intro hx; exact ⟨f.symm ⟨x, hx⟩, by simp⟩

lemma om_unc : ¬ Countable Om := by
  intro h
  have := Cardinal.mk_le_aleph0_iff.2 h
  rw [om_card] at this
  exact absurd this (not_le.2 Cardinal.aleph0_lt_aleph_one)

lemma pigeon {X : Type} (c : Om → X) (h : (Set.range c).Countable) :
    ∃ x ∈ Set.range c, ¬ {a | c a = x}.Countable := by
  by_contra hn
  push Not at hn
  apply om_unc
  rw [← Set.countable_univ_iff]
  refine (h.biUnion hn).mono fun a _ => ?_
  exact Set.mem_iUnion₂.2 ⟨c a, ⟨a, rfl⟩, rfl⟩

end OMA.S_mo_429837

open OMA.S_mo_429837 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_429837.main := by
  intro L hL T
  refine ⟨⟨?_, fun S hS m => ?_⟩, dich hL T, fun h1 h2 => ?_, fun e hr hp => ?_⟩
  · ext S
    exact ⟨fun ⟨m, hm⟩ => hm ▸ th_comp m, fun hS => th_surj hL hS⟩
  · constructor
    · intro hm
      obtain ⟨m', h⟩ := incl_surj hS m hm
      exact ⟨m', (same_iff hS m m').2 h⟩
    · rintro ⟨m', h⟩
      rw [← (same_iff hS m m').1 h]
      exact th_incl hS m'
  · have hc : (Comp T).Countable := by
      rcases dich hL T with h | ⟨f, f1, f2, -⟩
      · exact h
      · exfalso
        choose g hg using fun x => th_surj hL (f2 x)
        have hinj : Function.Injective g := fun x y hxy => f1 (by rw [← hg x, ← hg y, hxy])
        have h3 := Cardinal.mk_le_of_injective hinj
        rw [h1] at h3
        have h4 : #(ℕ → Bool) = 𝔠 := by simp
        rw [h4] at h3
        exact absurd h2 (not_lt.2 h3)
    obtain ⟨k⟩ : Nonempty (Om ≃ Iso T) := Cardinal.eq.1 (om_card.trans h1.symm)
    obtain ⟨S, ⟨a, ha⟩, hS⟩ := pigeon (fun a => Th (k a))
      (hc.mono (by rintro _ ⟨a, rfl⟩; exact th_comp _))
    have hSc : S ∈ Comp T := ha ▸ th_comp _
    refine ⟨S, hSc, le_antisymm ?_ ?_⟩
    · rw [← h1]; exact Cardinal.mk_le_of_injective (incl_inj hSc.1)
    · rw [← Cardinal.succ_aleph0, Order.succ_le_iff]
      by_contra hn
      have h5 : Countable (Iso S) := Cardinal.mk_le_aleph0_iff.1 (not_lt.1 hn)
      have h6 : Countable {m : Iso T | Th m = S} := (fib hSc).symm.injective.countable
      exact hS (Set.Countable.preimage_of_injOn (Set.countable_coe_iff.1 h6) k.injective.injOn)
  · obtain ⟨S, ⟨a, ha⟩, hS⟩ := pigeon _ hr
    have hSc : S ∈ Comp T := ha ▸ th_comp _
    obtain ⟨j, hj, hjr⟩ := enum _ hS
    refine ⟨S, hSc, j, hj, fun α => by rw [hjr]; exact Iff.rfl, ?_⟩
    rcases hp S hSc with hV | hg
    · refine Or.inl ⟨hV, ?_⟩
      refine Cardinal.eq.1 (le_antisymm ?_ ?_)
      · have hU : #{α : Om | Th (e.symm (Sum.inl α)) = S} ≤ ℵ₁ := (Cardinal.mk_set_le _).trans om_card.le
        have hV' : #{c : ℕ → Bool | Th (e.symm (Sum.inr c)) = S} ≤ ℵ₁ :=
          (Cardinal.mk_le_aleph0_iff.2 hV.to_subtype).trans Cardinal.aleph0_lt_aleph_one.le
        let q : Iso S → {α : Om | Th (e.symm (Sum.inl α)) = S} ⊕
            {c : ℕ → Bool | Th (e.symm (Sum.inr c)) = S} := fun m =>
          match h : e (incl hSc.1 m) with
          | Sum.inl α => Sum.inl ⟨α, by
              show Th (e.symm (Sum.inl α)) = S
              rw [← h, Equiv.symm_apply_apply]; exact th_incl hSc m⟩
          | Sum.inr c => Sum.inr ⟨c, by
              show Th (e.symm (Sum.inr c)) = S
              rw [← h, Equiv.symm_apply_apply]; exact th_incl hSc m⟩
        have hq : ∀ m, Sum.map Subtype.val Subtype.val (q m) = e (incl hSc.1 m) := by
          intro m
          simp only [q]
          split <;> simp_all
        have hqi : Function.Injective q := fun m m' h => by
          apply incl_inj hSc.1
          apply e.injective
          rw [← hq, ← hq, h]
        have h1 := Cardinal.mk_le_of_injective hqi
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at h1
        rw [om_card]
        exact h1.trans (Cardinal.add_le_of_le (Cardinal.aleph0_lt_aleph_one.le) hU hV')
      · refine Cardinal.mk_le_of_injective (f := fun α : Om => (fib hSc).symm
          ⟨e.symm (Sum.inl (j α)), show j α ∈ {α : Om | Th (e.symm (Sum.inl α)) = S} from
            hjr ▸ ⟨α, rfl⟩⟩) ?_
        intro α β h
        have h1 := congrArg Subtype.val ((fib hSc).symm.injective h)
        exact hj.injective (Sum.inl_injective (e.symm.injective h1))
    · exact Or.inr hg
