import OMAStatements.S_mo_416997

open OMA.S_mo_416997

namespace OMA.P416997

universe u

/-! ### Countable closure -/

def code : Fm → ℕ
  | .mem i j => 5 * Nat.pair i j
  | .eq i j => 5 * Nat.pair i j + 1
  | .neg f => 5 * code f + 2
  | .and f g => 5 * Nat.pair (code f) (code g) + 3
  | .ex f => 5 * code f + 4

lemma five {a b c : ℕ} (h : 5 * a + c = 5 * b + c) : a = b := by omega

lemma five' {a b : ℕ} (h : 5 * a = 5 * b) : a = b := by omega

lemma code_inj : Function.Injective code := by
  intro f
  induction f with
  | mem i j =>
    intro g h
    cases g <;> simp only [code] at h <;> try omega
    have h := Nat.pair_eq_pair.1 (five' h)
    rw [h.1, h.2]
  | eq i j =>
    intro g h
    cases g <;> simp only [code] at h <;> try omega
    have h := Nat.pair_eq_pair.1 (five h)
    rw [h.1, h.2]
  | neg f ih =>
    intro g h
    cases g <;> simp only [code] at h <;> try omega
    rw [ih (five h)]
  | and f f' ih ih' =>
    intro g h
    cases g <;> simp only [code] at h <;> try omega
    have h := Nat.pair_eq_pair.1 (five h)
    rw [ih h.1, ih' h.2]
  | ex f ih =>
    intro g h
    cases g <;> simp only [code] at h <;> try omega
    rw [ih (five h)]

instance : Countable Fm := code_inj.countable

lemma exists_closed {Z : Type u} (F : List Z → Set Z) (hF : ∀ l, (F l).Countable) (X₀ : Set Z)
    (h₀ : X₀.Countable) : ∃ X, X₀ ⊆ X ∧ X.Countable ∧ ∀ l, (∀ z ∈ l, z ∈ X) → F l ⊆ X := by
  let X : ℕ → Set Z := fun k => Nat.rec X₀ (fun _ Y => Y ∪ ⋃ l ∈ {l : List Z | ∀ z ∈ l, z ∈ Y}, F l) k
  have hX : ∀ k, X (k + 1) = X k ∪ ⋃ l ∈ {l : List Z | ∀ z ∈ l, z ∈ X k}, F l := fun k => rfl
  have hm : Monotone X := monotone_nat_of_le_succ fun k => by rw [hX]; exact Set.subset_union_left
  have hlist : ∀ Y : Set Z, Y.Countable → {l : List Z | ∀ z ∈ l, z ∈ Y}.Countable := by
    intro Y hY
    have : Countable Y := hY.to_subtype
    refine (Set.countable_range fun l : List Y => l.map Subtype.val).mono fun l hl => ?_
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨l', hl'⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      exact ⟨⟨a, hl a List.mem_cons_self⟩ :: l', by simpa using hl'⟩
  have hc : ∀ k, (X k).Countable := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => rw [hX]; exact ih.union ((hlist _ ih).biUnion fun l _ => hF l)
  refine ⟨⋃ k, X k, Set.subset_iUnion X 0, Set.countable_iUnion hc, fun l hl => ?_⟩
  have : ∃ k, ∀ z ∈ l, z ∈ X k := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨k, hk⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hl a List.mem_cons_self)
      refine ⟨max j k, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hm (le_max_left _ _) hj
      · exact hm (le_max_right _ _) (hk z hz)
  obtain ⟨k, hk⟩ := this
  refine Set.Subset.trans ?_ (Set.subset_iUnion X (k + 1))
  rw [hX]
  exact fun z hz => Or.inr (Set.mem_biUnion (show l ∈ {l : List Z | ∀ z ∈ l, z ∈ X k} from hk) hz)

lemma getD_mem {T : Set ZFSet.{0}} (h0 : ∅ ∈ T) {e : List ZFSet.{0}} (he : ∀ p ∈ e, p ∈ T) (j : ℕ) :
    e.getD j ∅ ∈ T := by
  by_cases hj : j < e.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact he _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
    exact h0

lemma cons_mem {T : Set ZFSet.{0}} {e : List ZFSet.{0}} (he : ∀ p ∈ e, p ∈ T) {x : ZFSet.{0}}
    (hx : x ∈ T) : ∀ p ∈ x :: e, p ∈ T := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hx
  · exact he p hp

/-- The Tarski criterion; the parameters are in the class `P`. -/
lemma tarski {S M P : Set ZFSet.{0}} (hSM : S ⊆ M) (hSP : S ⊆ P)
    (h : ∀ f e, (∀ p ∈ e, p ∈ P) → (∃ x ∈ M, Fm.Holds M f (x :: e)) → ∃ x ∈ S, Fm.Holds M f (x :: e))
    (f : Fm) : ∀ e, (∀ p ∈ e, p ∈ P) → (Fm.Holds S f e ↔ Fm.Holds M f e) := by
  induction f with
  | mem i j => exact fun e _ => Iff.rfl
  | eq i j => exact fun e _ => Iff.rfl
  | neg f ih => exact fun e he => not_congr (ih e he)
  | and f g ih ih' => exact fun e he => and_congr (ih e he) (ih' e he)
  | ex f ih =>
    intro e he
    constructor
    · rintro ⟨x, hx, hf⟩
      exact ⟨x, hSM hx, (ih _ (cons_mem he (hSP hx))).1 hf⟩
    · intro hf
      obtain ⟨x, hx, hf⟩ := h f e he hf
      exact ⟨x, hx, (ih _ (cons_mem he (hSP hx))).2 hf⟩

/-! ### The Mostowski collapse of the range of `g` -/

noncomputable def coll (g : ℕ → ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.fix fun x ih => ZFSet.range fun n : {n : ℕ // g n ∈ x} => ih (g n.1) n.2

lemma mem_coll (g : ℕ → ZFSet.{0}) (x z : ZFSet.{0}) :
    z ∈ coll g x ↔ ∃ y ∈ Set.range g, y ∈ x ∧ coll g y = z := by
  have : coll g x = ZFSet.range fun n : {n : ℕ // g n ∈ x} => coll g (g n.1) :=
    ZFSet.mem_wf.fix_eq _ _
  rw [this, ZFSet.mem_range]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨g n.1, ⟨n.1, rfl⟩, n.2, h⟩
  · rintro ⟨_, ⟨n, rfl⟩, h, h'⟩
    exact ⟨⟨n, h⟩, h'⟩

lemma coll_empty (g : ℕ → ZFSet.{0}) : coll g ∅ = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  obtain ⟨y, -, hy, -⟩ := (mem_coll g _ _).1 hz
  exact ZFSet.notMem_empty y hy

lemma coll_fix (g : ℕ → ZFSet.{0}) (c : Set ZFSet.{0}) (hc : ∀ x ∈ c, ∀ y ∈ x, y ∈ c)
    (hg : c ⊆ Set.range g) (x : ZFSet.{0}) : x ∈ c → coll g x = x := by
  induction x using ZFSet.mem_wf.induction with
  | _ x ih =>
    intro hx
    apply ZFSet.ext
    intro z
    rw [mem_coll]
    constructor
    · rintro ⟨y, -, hy, rfl⟩
      rw [ih y hy (hc x hx y hy)]; exact hy
    · intro hz
      exact ⟨z, hg (hc x hx z hz), hz, ih z hz (hc x hx z hz)⟩

section

variable {g : ℕ → ZFSet.{0}} {T : Set ZFSet.{0}}
  (hext : ∀ x ∈ T, ∀ y ∈ T, (∀ z ∈ Set.range g, z ∈ x ↔ z ∈ y) → x = y)
  (hdown : ∀ x ∈ T, ∀ z ∈ Set.range g, z ∈ x → z ∈ T)

include hext hdown

lemma coll_inj (x : ZFSet.{0}) : x ∈ T → ∀ y ∈ T, coll g x = coll g y → x = y := by
  induction x using ZFSet.mem_wf.induction with
  | _ x ih =>
    intro hx y hy h
    refine hext x hx y hy fun z hz => ⟨fun hzx => ?_, fun hzy => ?_⟩
    · obtain ⟨u, hu, huy, e⟩ := (mem_coll g y _).1 (h ▸ (mem_coll g x _).2 ⟨z, hz, hzx, rfl⟩)
      rw [ih z hzx (hdown x hx z hz hzx) u (hdown y hy u hu huy) e.symm]; exact huy
    · obtain ⟨u, hu, hux, e⟩ := (mem_coll g x _).1 (h ▸ (mem_coll g y _).2 ⟨z, hz, hzy, rfl⟩)
      rw [← ih u hux (hdown x hx u hu hux) z (hdown y hy z hz hzy) e]; exact hux

lemma coll_mem_iff (hT : T ⊆ Set.range g) {x y : ZFSet.{0}} (hx : x ∈ T) (hy : y ∈ T) :
    coll g x ∈ coll g y ↔ x ∈ y := by
  rw [mem_coll]
  constructor
  · rintro ⟨z, hz, hzy, e⟩
    rwa [coll_inj hext hdown z (hdown y hy z hz hzy) x hx e] at hzy
  · exact fun h => ⟨x, hT hx, h, rfl⟩

lemma coll_iso (hT : T ⊆ Set.range g) (h0 : ∅ ∈ T) {U : Set ZFSet.{0}} (hU : U ⊆ T) (f : Fm) :
    ∀ e, (∀ p ∈ e, p ∈ T) →
      (Fm.Holds (coll g '' U) f (e.map (coll g)) ↔ Fm.Holds U f e) := by
  have hget : ∀ (e : List ZFSet.{0}) i, (e.map (coll g)).getD i ∅ = coll g (e.getD i ∅) := by
    intro e i
    by_cases hi : i < e.length
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (not_lt.1 hi),
        List.getD_eq_default _ _ (by simpa using hi), coll_empty]
  induction f with
  | mem i j =>
    intro e he
    simp only [Fm.Holds, hget]
    exact coll_mem_iff hext hdown hT (getD_mem h0 he i) (getD_mem h0 he j)
  | eq i j =>
    intro e he
    simp only [Fm.Holds, hget]
    exact ⟨coll_inj hext hdown _ (getD_mem h0 he i) _ (getD_mem h0 he j), fun h => by rw [h]⟩
  | neg f ih => exact fun e he => not_congr (ih e he)
  | and f g ih ih' => exact fun e he => and_congr (ih e he) (ih' e he)
  | ex f ih =>
    intro e he
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      exact ⟨x, hx, (ih (x :: e) (cons_mem he (hU hx))).1 h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (ih (x :: e) (cons_mem he (hU hx))).2 h⟩

end

/-! ### The constructible hierarchy -/

lemma mem_L {a : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ L a ↔ ∃ b < a, x ∈ Def (L b) := by
  rw [L]; simp

lemma L_mono {a b : Ordinal.{0}} (h : a ≤ b) : L a ⊆ L b := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := mem_L.1 hx
  exact mem_L.2 ⟨c, hc.trans_le h, hx⟩

lemma L_trans {a : Ordinal.{0}} {x z : ZFSet.{0}} (hx : x ∈ L a) (hz : z ∈ x) : z ∈ L a := by
  obtain ⟨b, hb, f, e, he, h⟩ := mem_L.1 hx
  exact L_mono hb.le ((h z).1 hz).1

lemma L_sub_Def (a : Ordinal.{0}) : L a ⊆ Def (L a) := by
  intro x hx
  refine ⟨.mem 0 1, [x], by simpa using hx, fun z => ?_⟩
  show z ∈ x ↔ z ∈ L a ∧ z ∈ x
  exact ⟨fun h => ⟨L_trans hx h, h⟩, fun h => h.2⟩

lemma L_set (a : Ordinal.{0}) : ∃ s : ZFSet.{0}, ∀ z, z ∈ s ↔ z ∈ L a := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    choose s hs using ih
    refine ⟨ZFSet.sep (fun z => z ∈ L a) (ZFSet.sUnion
      (ZFSet.range fun b : Set.Iio a => ZFSet.powerset (s b.1 b.2))), fun z => ?_⟩
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨b, hb, f, e, he, hz⟩ := mem_L.1 h
    refine ⟨_, ZFSet.mem_range.2 ⟨⟨b, hb⟩, rfl⟩, ZFSet.mem_powerset.2 fun y hy => ?_⟩
    exact (hs b hb y).2 ((hz y).1 hy).1

lemma list_lift (h : ZFSet.{0} → ZFSet.{0}) (U : Set ZFSet.{0}) (l : List ZFSet.{0}) :
    (∀ p ∈ l, p ∈ h '' U) → ∃ l' : List ZFSet.{0}, (∀ p ∈ l', p ∈ U) ∧ l'.map h = l := by
  induction l with
  | nil => exact fun _ => ⟨[], by simp, rfl⟩
  | cons a l ih =>
    intro hl
    obtain ⟨l', h1, h2⟩ := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
    obtain ⟨b, hb, rfl⟩ := hl a List.mem_cons_self
    exact ⟨b :: l', cons_mem h1 hb, by simp [h2]⟩

abbrev Z := ZFSet.{0} ⊕ Ordinal.{0}

/-- A countable class of sets and ordinals with the closure properties used for condensation. -/
structure Hull (κ : Ordinal.{0}) (A : Set ZFSet.{0}) (B : Set Ordinal.{0}) : Prop where
  empty : ∅ ∈ A
  top : κ ∈ B
  sk : ∀ δ ∈ B, ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ A) →
    (∃ x ∈ L δ, f.Holds (L δ) (x :: e)) → ∃ x ∈ A ∩ L δ, f.Holds (L δ) (x :: e)
  df : ∀ δ ∈ B, ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ A) →
    ∃ y ∈ A, ∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e
  st : ∀ β ∈ B, ∀ y ∈ A, y ∈ L β → ∃ δ ∈ B, δ < β ∧ ∃ (f : Fm) (e : List ZFSet.{0}),
    (∀ p ∈ e, p ∈ A ∩ L δ) ∧ ∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e

lemma exists_hull (κ : Ordinal.{0}) (c : Set ZFSet.{0}) (hc : c.Countable) :
    ∃ A B, c ⊆ A ∧ A.Countable ∧ B.Countable ∧ Hull κ A B := by
  classical
  choose sL hsL using L_set
  have hw : ∀ (δ : Ordinal.{0}) (f : Fm) (e : List ZFSet.{0}), ∃ x,
      (∃ x ∈ L δ, f.Holds (L δ) (x :: e)) → x ∈ L δ ∧ f.Holds (L δ) (x :: e) := by
    intro δ f e
    by_cases h : ∃ x ∈ L δ, f.Holds (L δ) (x :: e)
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose w hw using hw
  have hE : ∀ (β : Ordinal.{0}) (y : ZFSet.{0}), ∃ (δ : Ordinal.{0}) (f : Fm) (e : List ZFSet.{0}),
      y ∈ L β → δ < β ∧ (∀ p ∈ e, p ∈ L δ) ∧ ∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e := by
    intro β y
    by_cases h : y ∈ L β
    · obtain ⟨δ, hδ, f, e, h1, h2⟩ := mem_L.1 h
      exact ⟨δ, f, e, fun _ => ⟨hδ, h1, h2⟩⟩
    · exact ⟨0, .eq 0 0, [], fun h' => absurd h' h⟩
  choose Eδ Ef Ee hE using hE
  let d : Ordinal.{0} → Fm → List ZFSet.{0} → ZFSet.{0} := fun δ f e =>
    ZFSet.sep (fun z => f.Holds (L δ) (z :: e)) (sL δ)
  have hd : ∀ δ f e z, z ∈ d δ f e ↔ z ∈ defSet (L δ) f e := by
    intro δ f e z
    show z ∈ ZFSet.sep _ _ ↔ _
    rw [ZFSet.mem_sep, hsL]
    exact Iff.rfl
  let F' : Ordinal.{0} → List ZFSet.{0} → Set Z := fun δ e =>
    ((Set.range fun f => (Sum.inl (w δ f e) : Z)) ∪ Set.range fun f => (Sum.inl (d δ f e) : Z)) ∪
      (insert (Sum.inr (Eδ δ (e.getD 0 ∅)) : Z) (Sum.inl '' {p | p ∈ Ee δ (e.getD 0 ∅)}))
  have hF' : ∀ δ e, (F' δ e).Countable := fun δ e =>
    ((Set.countable_range _).union (Set.countable_range _)).union
      (((List.finite_toSet _).countable.image _).insert _)
  let F : List Z → Set Z := fun l => match l with
    | Sum.inr δ :: t => F' δ (t.filterMap Sum.getLeft?)
    | _ => ∅
  have hF : ∀ l, (F l).Countable := by
    intro l
    match l with
    | Sum.inr δ :: t => exact hF' _ _
    | [] => exact Set.countable_empty
    | Sum.inl _ :: _ => exact Set.countable_empty
  obtain ⟨X, hX0, hXc, hX⟩ := exists_closed F hF
    (insert (Sum.inr κ : Z) (Sum.inl '' insert ∅ c)) (((hc.insert _).image _).insert _)
  have hcl : ∀ δ e, (Sum.inr δ : Z) ∈ X → (∀ p ∈ e, (Sum.inl p : Z) ∈ X) → F' δ e ⊆ X := by
    intro δ e hδ he
    have h1 := hX (Sum.inr δ :: e.map Sum.inl) (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hδ
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        exact he p hp)
    have h2 : ∀ e : List ZFSet.{0},
        (e.map (Sum.inl : ZFSet.{0} → Z)).filterMap Sum.getLeft? = e := by
      intro e
      induction e with
      | nil => rfl
      | cons a e ih =>
        show a :: (e.map (Sum.inl : ZFSet.{0} → Z)).filterMap Sum.getLeft? = a :: e
        rw [ih]
    have h3 : F (Sum.inr δ :: e.map Sum.inl) = F' δ e := by
      show F' δ ((e.map (Sum.inl : ZFSet.{0} → Z)).filterMap Sum.getLeft?) = _
      rw [h2]
    rwa [h3] at h1
  refine ⟨{x | (Sum.inl x : Z) ∈ X}, {δ | (Sum.inr δ : Z) ∈ X}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => hX0 (Or.inr ⟨x, Or.inr hx, rfl⟩)
  · exact hXc.preimage_of_injOn (f := (Sum.inl : ZFSet.{0} → Z)) Sum.inl_injective.injOn
  · exact hXc.preimage_of_injOn (f := (Sum.inr : Ordinal.{0} → Z)) Sum.inr_injective.injOn
  · exact hX0 (Or.inr ⟨∅, Or.inl rfl, rfl⟩)
  · exact hX0 (Or.inl rfl)
  · intro δ hδ f e he h
    have h1 := hw δ f e h
    exact ⟨w δ f e, ⟨hcl δ e hδ he (Or.inl (Or.inl ⟨f, rfl⟩)), h1.1⟩, h1.2⟩
  · intro δ hδ f e he
    exact ⟨d δ f e, hcl δ e hδ he (Or.inl (Or.inr ⟨f, rfl⟩)), hd δ f e⟩
  · intro β hβ y hy hyβ
    obtain ⟨h1, h2, h3⟩ := hE β y hyβ
    have h4 := hcl β [y] hβ (by simpa using hy)
    refine ⟨Eδ β y, h4 (Or.inr (Or.inl rfl)), h1, Ef β y, Ee β y, fun p hp => ⟨?_, h2 p hp⟩, h3⟩
    exact h4 (Or.inr (Or.inr ⟨p, hp, rfl⟩))

lemma condense (κ : Ordinal.{0}) (c : Set ZFSet.{0}) (hc : c.Countable)
    (hct : ∀ x ∈ c, ∀ y ∈ x, y ∈ c) (hcκ : c ⊆ L κ) :
    ∃ α < Ordinal.omega.{0} 1, c ⊆ L α ∧ ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ c) →
      (f.Holds (L α) e ↔ f.Holds (L κ) e) := by
  classical
  obtain ⟨A, B, hcA, hAc, hBc, H⟩ := exists_hull κ c hc
  obtain ⟨g, hg⟩ := hAc.exists_eq_range ⟨∅, H.empty⟩
  let T : Set ZFSet.{0} := {x | x ∈ A ∧ (x = ∅ ∨ x ∈ L κ)}
  have hTA : T ⊆ Set.range g := fun x hx => hg ▸ hx.1
  have hT0 : ∅ ∈ T := ⟨H.empty, Or.inl rfl⟩
  have hmemκ : ∀ x ∈ T, ∀ z ∈ x, z ∈ L κ := by
    rintro x ⟨-, rfl | hx⟩ z hz
    · exact absurd hz (ZFSet.notMem_empty z)
    · exact L_trans hx hz
  have hsep : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ x, z ∉ y → ∃ z ∈ A, z ∈ x ∧ z ∉ y := by
    intro x hx y hy z hz hzy
    obtain ⟨z', h1, h2⟩ := H.sk κ H.top (.and (.mem 0 1) (.neg (.mem 0 2))) [x, y]
      (by simp [hx.1, hy.1]) ⟨z, hmemκ x hx z hz, by simpa [Fm.Holds] using ⟨hz, hzy⟩⟩
    exact ⟨z', h1.1, by simpa [Fm.Holds] using h2⟩
  have hext : ∀ x ∈ T, ∀ y ∈ T, (∀ z ∈ Set.range g, z ∈ x ↔ z ∈ y) → x = y := by
    intro x hx y hy h
    rw [← hg] at h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      by_contra hzy
      obtain ⟨z', h1, h2, h3⟩ := hsep x hx y hy z hz hzy
      exact h3 ((h z' h1).1 h2)
    · intro hz
      by_contra hzx
      obtain ⟨z', h1, h2, h3⟩ := hsep y hy x hx z hz hzx
      exact h3 ((h z' h1).2 h2)
  have hdown : ∀ x ∈ T, ∀ z ∈ Set.range g, z ∈ x → z ∈ T := fun x hx z hz hzx =>
    ⟨hg ▸ hz, Or.inr (hmemκ x hx z hzx)⟩
  have hUT : ∀ δ ≤ κ, A ∩ L δ ⊆ T := fun δ hδ x hx => ⟨hx.1, Or.inr (L_mono hδ hx.2)⟩
  -- truth in a level and in the image of its part in the hull
  have htruth : ∀ δ ∈ B, δ ≤ κ → ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ T) →
      (f.Holds (coll g '' (A ∩ L δ)) (e.map (coll g)) ↔ f.Holds (L δ) e) := by
    intro δ hδ hδκ f e he
    refine (coll_iso hext hdown hTA hT0 (hUT δ hδκ) f e he).trans ?_
    exact tarski (P := A) Set.inter_subset_right Set.inter_subset_left (H.sk δ hδ) f e
      fun p hp => (he p hp).1
  -- the image of a definable set
  have hdef : ∀ δ ∈ B, δ ≤ κ → ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ A ∩ L δ) →
      ∀ y, (∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e) →
      ∀ v, v ∈ coll g y ↔ v ∈ defSet (coll g '' (A ∩ L δ)) f (e.map (coll g)) := by
    intro δ hδ hδκ f e he y hy v
    have he' : ∀ p ∈ e, p ∈ T := fun p hp => hUT δ hδκ (he p hp)
    rw [mem_coll, ← hg]
    constructor
    · rintro ⟨z, hzA, hzy, rfl⟩
      have h1 := (hy z).1 hzy
      exact ⟨⟨z, ⟨hzA, h1.1⟩, rfl⟩,
        (htruth δ hδ hδκ f (z :: e) (cons_mem he' (hUT δ hδκ ⟨hzA, h1.1⟩))).2 h1.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      refine ⟨z, hz.1, (hy z).2 ⟨hz.2, ?_⟩, rfl⟩
      exact (htruth δ hδ hδκ f (z :: e) (cons_mem he' (hUT δ hδκ hz))).1 h
  -- condensation
  have key : ∀ β, β ∈ B → β ≤ κ → ∃ α < Ordinal.omega.{0} 1, coll g '' (A ∩ L β) = L α := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ hβκ
      let I : Type 1 := {δ : Ordinal.{0} // δ ∈ B ∧ δ < β}
      have hI : Countable I := (hBc.mono fun δ (hδ : δ ∈ B ∧ δ < β) => hδ.1).to_subtype
      have ih' : ∀ i : I, ∃ α < Ordinal.omega.{0} 1, coll g '' (A ∩ L i.1) = L α := fun i =>
        ih i.1 i.2.2 i.2.1 (i.2.2.le.trans hβκ)
      choose a ha haL using ih'
      have hsucc : ∀ i, Order.succ (a i) < Ordinal.omega.{0} 1 := fun i =>
        (Cardinal.isSuccLimit_omega 1).succ_lt (ha i)
      refine ⟨⨆ i, Order.succ (a i), Ordinal.iSup_lt_omega_one hsucc, ?_⟩
      have hle : ∀ i, a i < ⨆ i, Order.succ (a i) := fun i =>
        lt_of_lt_of_le (Order.lt_succ _) (Ordinal.le_iSup (fun i => Order.succ (a i)) i)
      ext u
      constructor
      · rintro ⟨y, ⟨hyA, hyβ⟩, rfl⟩
        obtain ⟨δ, hδ, hδβ, f, e, he, hy⟩ := H.st β hβ y hyA hyβ
        let i : I := ⟨δ, hδ, hδβ⟩
        refine mem_L.2 ⟨a i, hle i, f, e.map (coll g), ?_, ?_⟩
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          rw [← haL i]
          exact ⟨q, he q hq, rfl⟩
        · rw [← haL i]
          exact hdef δ hδ (hδβ.le.trans hβκ) f e he y hy
      · intro hu
        obtain ⟨ξ, hξ, hu⟩ := mem_L.1 hu
        obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hξ
        have hu' : u ∈ Def (L (a i)) := by
          rcases (Order.lt_succ_iff.1 hi).lt_or_eq with h | h
          · exact L_sub_Def _ (mem_L.2 ⟨ξ, h, hu⟩)
          · exact h ▸ hu
        obtain ⟨f, e', he', hu'⟩ := hu'
        rw [← haL i] at he' hu'
        obtain ⟨e, he, rfl⟩ := list_lift _ _ e' he'
        obtain ⟨y, hyA, hy⟩ := H.df i.1 i.2.1 f e fun p hp => (he p hp).1
        refine ⟨y, ⟨hyA, mem_L.2 ⟨i.1, i.2.2, f, e, fun p hp => (he p hp).2, hy⟩⟩, ?_⟩
        apply ZFSet.ext
        intro v
        rw [hdef i.1 i.2.1 (i.2.2.le.trans hβκ) f e he y hy v, hu' v]
  obtain ⟨α, hα, hL⟩ := key κ H.top le_rfl
  have hfix := coll_fix g c hct (hg ▸ hcA)
  refine ⟨α, hα, fun x hx => ?_, fun f e he => ?_⟩
  · rw [← hL]
    exact ⟨x, ⟨hcA hx, hcκ hx⟩, hfix x hx⟩
  · have h1 := htruth κ H.top le_rfl f e fun p hp => ⟨hcA (he p hp), Or.inr (hcκ (he p hp))⟩
    have h2 : e.map (coll g) = e := by
      conv_rhs => rw [← List.map_id e]
      exact List.map_congr_left fun p hp => hfix p (he p hp)
    rw [h2, hL] at h1
    exact h1

end OMA.P416997

open OMA.P416997

theorem OMA.solution : type_of% @OMA.S_mo_416997.main := by
  intro c hc hct
  refine ⟨fun κ hκ => condense κ c hc hct hκ, fun T hT => ⟨?_, ?_⟩⟩
  · rintro ⟨α, -, h1, h2⟩
    exact ⟨α, h1, h2⟩
  · rintro ⟨κ, h1, h2⟩
    obtain ⟨α, hα, h3, h4⟩ := condense κ c hc hct h1
    exact ⟨α, hα, h3, fun t ht => (h4 t.1 t.2 (hT t ht)).2 (h2 t ht)⟩
