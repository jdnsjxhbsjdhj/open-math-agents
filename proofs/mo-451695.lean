import OMAStatements.S_mo_451695
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_451695 FirstOrder Cardinal Ordinal

theorem mem_L {x : ZFSet.{0}} {a : Ordinal.{0}} :
    x ∈ L a ↔ ∃ b, ∃ _ : b < a, x ∈ Def (L b) := by
  rw [L]; rfl

theorem mem_Refl {x a : Ordinal.{0}} : a ∈ Refl x ↔ ∀ y, ∀ _ : y < x, Reflects a (Refl y) := by
  rw [Refl]; rfl

theorem L_mono {a b : Ordinal.{0}} (h : a ≤ b) : L a ⊆ L b := by
  intro x hx
  obtain ⟨c, hc, h'⟩ := mem_L.1 hx
  exact mem_L.2 ⟨c, hc.trans_le h, h'⟩

theorem Refl_anti {x y : Ordinal.{0}} (h : y ≤ x) : Refl x ⊆ Refl y := by
  intro a ha
  rw [mem_Refl] at ha ⊢
  exact fun z hz => ha z (hz.trans_le h)

theorem Reflects.mono {a : Ordinal.{0}} {C D : Set Ordinal.{0}} (h : Reflects a C) (hs : C ⊆ D) :
    Reflects a D := by
  intro n φ p hp
  obtain ⟨b, hb, h1, h2⟩ := h n φ p hp
  exact ⟨b, hs hb, h1, h2⟩

theorem holds_top (a : Ordinal.{0}) :
    Holds a (⊤ : soLang.Formula (Fin 0)) (fun k => k.elim0) :=
  ⟨fun k => k.elim0, fun V => by
    letI := soStr (L a) V
    exact FirstOrder.Language.Formula.realize_top.2 trivial⟩

theorem succ_step (x a : Ordinal.{0}) : a ∈ Refl (x + 1) ↔ Reflects a (Refl x) := by
  rw [mem_Refl]
  constructor
  · exact fun h => h x (lt_add_one x)
  · exact fun h y hy => Reflects.mono h (Refl_anti (Order.lt_add_one_iff.1 hy))

theorem le_of_mem (a : Ordinal.{0}) : ∀ x, a ∈ Refl x → x ≤ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x hx
    by_contra! hlt
    obtain ⟨b, hb, hba, -⟩ := mem_Refl.1 hx a hlt 0 _ _ (holds_top a)
    exact absurd (ih b hba a hb) (not_le.2 hba)

theorem exact_step (x y a : Ordinal.{0}) (ha : a ∈ Refl x) (hy : y < x) :
    Reflects a (Refl y \ Refl (y + 1)) := by
  intro n φ p hp
  have hex : ∃ b, b ∈ Refl y ∧ b < a ∧ Holds b φ p := mem_Refl.1 ha y hy n φ p hp
  obtain ⟨b, ⟨hb, hba, hbp⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
    {b | b ∈ Refl y ∧ b < a ∧ Holds b φ p} hex
  refine ⟨b, ⟨hb, fun h => ?_⟩, hba, hbp⟩
  obtain ⟨c, hc, hcb, hcp⟩ := (succ_step y b).1 h n φ p hbp
  exact hmin c ⟨hc, hcb.trans hba, hcp⟩ hcb

instance : Countable (Σ l, SOSymb l) := by
  refine Function.Injective.countable
    (f := fun s : (Σ l, SOSymb l) => (match s with
      | ⟨_, .mem⟩ => none
      | ⟨_, .var i n⟩ => some (i, n) : Option (ℕ × ℕ))) ?_
  rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h
  rfl

instance : Countable (Σ l, MemSymb l) := by
  refine Function.Injective.countable (f := fun _ : (Σ l, MemSymb l) => ()) ?_
  rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ h
  rfl

theorem countable_formula (K : FirstOrder.Language.{0, 0}) [Countable K.Symbols] (n : ℕ) :
    Countable (K.Formula (Fin n)) := by
  have h : Countable (Σ m, K.BoundedFormula (Fin n) m) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine FirstOrder.Language.BoundedFormula.card_le.trans ?_
    have : K.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 inferInstance
    simp [this]
  exact Function.Injective.countable
    (f := fun φ : K.Formula (Fin n) => (⟨0, φ⟩ : Σ m, K.BoundedFormula (Fin n) m))
    (fun a b h => by simpa using h)

instance (n : ℕ) : Countable (soLang.Formula (Fin n)) := by
  haveI : Countable soLang.Symbols := by
    haveI : Countable (Σ l, soLang.Functions l) := by
      haveI : IsEmpty (Σ l, soLang.Functions l) := ⟨fun s => Empty.elim s.2⟩
      infer_instance
    haveI : Countable (Σ l, soLang.Relations l) := inferInstanceAs (Countable (Σ l, SOSymb l))
    unfold FirstOrder.Language.Symbols
    infer_instance
  exact countable_formula _ n

instance (n : ℕ) : Countable (setLang.Formula (Fin n)) := by
  haveI : Countable setLang.Symbols := by
    haveI : Countable (Σ l, setLang.Functions l) := by
      haveI : IsEmpty (Σ l, setLang.Functions l) := ⟨fun s => Empty.elim s.2⟩
      infer_instance
    haveI : Countable (Σ l, setLang.Relations l) := inferInstanceAs (Countable (Σ l, MemSymb l))
    unfold FirstOrder.Language.Symbols
    infer_instance
  exact countable_formula _ n

theorem Def_countable (X : Set ZFSet.{0}) (hX : X.Countable) : (Def X).Countable := by
  haveI := hX.to_subtype
  have h : ∀ x : Def X, ∃ i : (Σ n, setLang.Formula (Fin (n + 1)) × (Fin n → X)),
      ∀ y, y ∈ x.1 ↔ ∃ h : y ∈ X, i.2.1.Realize (Fin.cons ⟨y, h⟩ i.2.2) := by
    rintro ⟨x, n, φ, p, h⟩
    exact ⟨⟨n, φ, p⟩, h⟩
  choose f hf using h
  refine Set.countable_coe_iff.1 (Function.Injective.countable (f := f) ?_)
  intro x x' hx
  apply Subtype.ext
  apply ZFSet.ext
  intro y
  rw [hf x y, hf x' y, hx]

theorem Iio_countable {a : Ordinal.{0}} (ha : a < ω_ 1) : (Set.Iio a).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal]
  have h := lt_omega_iff_card_lt.1 ha
  have h3 : Cardinal.lift.{1, 0} (ℵ_ 1) = ℵ_ 1 := by simp
  rw [← h3, Cardinal.lift_lt]
  exact h

theorem L_countable (a : Ordinal.{0}) : a < ω_ 1 → (L a).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have : L a = ⋃ b ∈ Set.Iio a, Def (L b) := by
      ext x; rw [mem_L]; simp
    rw [this]
    exact (Iio_countable ha).biUnion fun b hb => Def_countable _ (ih b hb (lt_trans hb ha))

/-- `c` bounds witnesses for data below `b`. -/
def P (D : Ordinal.{0} → Set Ordinal.{0}) (b c : Ordinal.{0}) : Prop :=
  ∀ y ≤ b, ∀ (n : ℕ) (φ : soLang.Formula (Fin n)) (p : Fin n → ZFSet.{0}), (∀ k, p k ∈ L b) →
    (∃ d ∈ D y, d < ω_ 1 ∧ Holds d φ p) → ∃ d ∈ D y, d < c ∧ Holds d φ p

theorem exists_P (D : Ordinal.{0} → Set Ordinal.{0}) (b : Ordinal.{0}) (hb : b < ω_ 1) :
    ∃ c < ω_ 1, b < c ∧ P D b c := by
  have hlim : Order.IsSuccLimit (ω_ 1 : Ordinal.{0}) := isSuccLimit_omega 1
  have hb1 : b + 1 < ω_ 1 := hlim.add_one_lt hb
  haveI := (L_countable b hb).to_subtype
  haveI := (Iio_countable hb1).to_subtype
  have h : ∀ i : Set.Iio (b + 1) × (Σ n, soLang.Formula (Fin n) × (Fin n → L b)),
      ∃ c < ω_ 1, (∃ d ∈ D i.1, d < ω_ 1 ∧ Holds d i.2.2.1 (fun k => (i.2.2.2 k).1)) →
        ∃ d ∈ D i.1, d < c ∧ Holds d i.2.2.1 (fun k => (i.2.2.2 k).1) := by
    intro i
    by_cases hi : ∃ d ∈ D i.1, d < ω_ 1 ∧ Holds d i.2.2.1 (fun k => (i.2.2.2 k).1)
    · obtain ⟨d, h1, h2, h3⟩ := hi
      exact ⟨d + 1, hlim.add_one_lt h2, fun _ => ⟨d, h1, lt_add_one d, h3⟩⟩
    · exact ⟨b, hb, fun h => absurd h hi⟩
  choose f hf1 hf2 using h
  refine ⟨max (b + 1) (⨆ i, f i), max_lt hb1 (Ordinal.iSup_lt_omega_one hf1),
    lt_max_of_lt_left (lt_add_one b), ?_⟩
  intro y hy n φ p hp hd
  obtain ⟨d, h1, h2, h3⟩ :=
    hf2 ⟨⟨y, Order.lt_add_one_iff.2 hy⟩, ⟨n, φ, fun k => ⟨p k, hp k⟩⟩⟩ hd
  refine ⟨d, h1, lt_max_of_lt_right (h2.trans_le ?_), h3⟩
  haveI : Small.{0} (Set.Iio (b + 1) × (Σ n, soLang.Formula (Fin n) × (Fin n → L b))) :=
    Countable.toSmall _
  exact Ordinal.le_iSup f _

theorem club (D : Ordinal.{0} → Set Ordinal.{0}) :
    ∃ C : Set (Set.Iio (ω_ 1 : Ordinal.{0})), IsClub C ∧
      ∀ a ∈ C, 0 < a.1 ∧ ∀ y < a.1, a.1 ∈ D y → Reflects a.1 (D y) := by
  refine ⟨{a | 0 < a.1 ∧ ∀ b < a.1, ∃ c < a.1, b < c ∧ P D b c}, ⟨?_, ?_⟩, ?_⟩
  · intro d hd hne _ a ha
    refine ⟨?_, fun b hb => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact (hd hx).1.trans_le (ha.1 hx)
    · obtain ⟨x, hx, hbx⟩ := (lt_isLUB_iff ha (b := ⟨b, hb.trans a.2⟩)).1 hb
      obtain ⟨c, hc, h⟩ := (hd hx).2 b hbx
      exact ⟨c, hc.trans_le (ha.1 hx), h⟩
  · intro a
    choose g hg1 hg2 hg3 using fun b : Set.Iio (ω_ 1 : Ordinal.{0}) => exists_P D b.1 b.2
    let s : ℕ → Set.Iio (ω_ 1 : Ordinal.{0}) := fun n => Nat.rec a (fun _ b => ⟨g b, hg1 b⟩) n
    have hs : ∀ n, (s (n + 1)).1 = g (s n) := fun n => rfl
    have hle : ∀ n, (s n).1 ≤ ⨆ n, (s n).1 := fun n => Ordinal.le_iSup (fun n => (s n).1) n
    have hlt : ∀ n, (s n).1 < ⨆ n, (s n).1 := fun n =>
      (hg2 (s n)).trans_le (hle (n + 1))
    refine ⟨⟨⨆ n, (s n).1, Ordinal.iSup_lt_omega_one fun n => (s n).2⟩, ⟨?_, ?_⟩, hle 0⟩
    · exact bot_le.trans_lt (hlt 0)
    · intro b hb
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hb
      refine ⟨g (s n), hlt (n + 1), hn.trans (hg2 _), ?_⟩
      intro y hy m φ p hp hd
      exact hg3 (s n) y (hy.trans hn.le) m φ p (fun k => L_mono hn.le (hp k)) hd
  · rintro a ⟨h0, ha⟩
    refine ⟨h0, fun y hy hD n φ p hp => ?_⟩
    have h : ∀ k, ∃ b < a.1, p k ∈ L b := by
      intro k
      obtain ⟨b, hb, h⟩ := mem_L.1 (hp.1 k)
      obtain ⟨c, hc, hbc, -⟩ := ha b hb
      exact ⟨c, hc, mem_L.2 ⟨b, hbc, h⟩⟩
    choose b hb hpb using h
    have hB : max y (Finset.univ.sup b) < a.1 :=
      max_lt hy ((Finset.sup_lt_iff (by simpa using h0)).2 fun k _ => hb k)
    obtain ⟨c, hc, -, hP⟩ := ha _ hB
    obtain ⟨d, h1, h2, h3⟩ := hP y (le_max_left _ _) n φ p
      (fun k => L_mono ((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)) (hpb k))
      ⟨a.1, hD, a.2, hp⟩
    exact ⟨d, h1, h2.trans hc, h3⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_451695 in
theorem OMA.solution : type_of% @OMA.S_mo_451695.main := by
  refine ⟨fun a => ?_, succ_step, fun x a => le_of_mem a x, ?_, exact_step, fun D => ?_⟩
  · have h0 : Refl 0 = Set.univ := by
      ext b
      simp [mem_Refl]
    have := succ_step 0 a
    rwa [zero_add, h0] at this
  · obtain ⟨C, hC, h⟩ := club Refl
    refine ⟨C, hC, fun a ha => ?_⟩
    have key : ∀ y, y ≤ a.1 → a.1 ∈ Refl y := by
      intro y
      induction y using WellFoundedLT.induction with
      | ind y ih =>
        intro hy
        exact mem_Refl.2 fun z hz => (h a ha).2 z (hz.trans_le hy) (ih z hz (hz.le.trans hy))
    exact key _ le_rfl
  · obtain ⟨C, hC, h⟩ := club fun _ => D
    exact ⟨C, hC, fun a ha => (h a ha).2 0 (h a ha).1⟩
