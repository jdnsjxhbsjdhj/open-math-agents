import OMAStatements.S_mo_378618
import Mathlib

namespace OMA_Helpers
open FirstOrder OMA.S_mo_378618

variable {V : ZFSet.{0}}

/-- Parameter-free definability in the structure of subsets of `V`. -/
def D {α : Type} (P : (α → SubV V) → Prop) : Prop :=
  ∃ φ : Lset.Formula α, ∀ v, φ.Realize v ↔ P v

theorem D.not {α : Type} {P : (α → SubV V) → Prop} (h : D P) : D fun v => ¬ P v := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.not, fun v => by rw [Language.Formula.realize_not, h]⟩

theorem D.imp {α : Type} {P Q : (α → SubV V) → Prop} (h : D P) (h' : D Q) :
    D fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.imp ψ, fun v => by rw [Language.Formula.realize_imp, h, h']⟩

theorem D.congr {α : Type} {P Q : (α → SubV V) → Prop} (h : D P) (e : ∀ v, P v ↔ Q v) : D Q := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, fun v => (h v).trans (e v)⟩

theorem D.and {α : Type} {P Q : (α → SubV V) → Prop} (h : D P) (h' : D Q) :
    D fun v => P v ∧ Q v :=
  (h.imp h'.not).not.congr fun v => by tauto

theorem D.or {α : Type} {P Q : (α → SubV V) → Prop} (h : D P) (h' : D Q) :
    D fun v => P v ∨ Q v :=
  (h.not.imp h').congr fun v => by tauto

theorem D.iff {α : Type} {P Q : (α → SubV V) → Prop} (h : D P) (h' : D Q) :
    D fun v => (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto

theorem D.exs {α β : Type} [Finite β] {P : (α → SubV V) → (β → SubV V) → Prop}
    (h : D fun v : α ⊕ β → SubV V => P (fun i => v (.inl i)) (fun i => v (.inr i))) :
    D fun v => ∃ x, P v x := by
  obtain ⟨φ, h⟩ := h
  refine ⟨φ.iExs β, fun v => ?_⟩
  rw [Language.Formula.realize_iExs]
  exact exists_congr fun x => h _

theorem D.alls {α β : Type} [Finite β] {P : (α → SubV V) → (β → SubV V) → Prop}
    (h : D fun v : α ⊕ β → SubV V => P (fun i => v (.inl i)) (fun i => v (.inr i))) :
    D fun v => ∀ x, P v x :=
  (D.exs (P := fun v x => ¬ P v x) h.not).not.congr fun v => by simp

theorem D.ex {α : Type} {P : (α → SubV V) → SubV V → Prop}
    (h : D fun v : α ⊕ Unit → SubV V => P (fun i => v (.inl i)) (v (.inr ()))) :
    D fun v => ∃ x, P v x :=
  (D.exs (β := Unit) (P := fun v x => P v (x ())) h).congr fun v =>
    ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩

theorem D.all {α : Type} {P : (α → SubV V) → SubV V → Prop}
    (h : D fun v : α ⊕ Unit → SubV V => P (fun i => v (.inl i)) (v (.inr ()))) :
    D fun v => ∀ x, P v x :=
  (D.ex (P := fun v x => ¬ P v x) h.not).not.congr fun v => by simp

theorem D.eq {α : Type} (a b : α) : D fun v : α → SubV V => v a = v b :=
  ⟨(Language.Term.var a).equal (Language.Term.var b), fun v => by
    simp [Language.Formula.realize_equal]⟩

theorem D.mem {α : Type} (a b : α) : D fun v : α → SubV V => (v a).1 ∈ (v b).1 :=
  ⟨Language.Relations.formula (L := Lset) (n := 2) MemRel.mem
    ![Language.Term.var a, Language.Term.var b], fun _ => Iff.rfl⟩

theorem D.false {α : Type} : D fun _ : α → SubV V => False :=
  ⟨⊥, fun v => by simp [Language.Formula.realize_bot]⟩

theorem D.fin {ι : Type*} {α : Type} [Finite ι] {P : ι → (α → SubV V) → Prop}
    (h : ∀ i, D (P i)) : D fun v => ∀ i, P i v := by
  classical
  haveI := Fintype.ofFinite ι
  have : ∀ s : Finset ι, D fun v => ∀ i ∈ s, P i v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (D.false.not).congr fun v => by simp
    | insert a s _ ih => exact ((h a).and ih).congr fun v => by simp
  exact (this Finset.univ).congr fun v => by simp

theorem D.elem {α : Type} {P : (α → SubV V) → Prop} (h : D P) (j : SubV V ↪ₑ[Lset] SubV V)
    (v : α → SubV V) : P (fun i => j (v i)) ↔ P v := by
  obtain ⟨φ, h⟩ := h
  rw [← h, ← h]
  exact j.map_formula φ v

theorem D.inV (hp : ∀ x ∈ V, ∀ y ∈ V, ({x, y} : ZFSet.{0}) ∈ V) {α : Type} (a : α) :
    D fun v : α → SubV V => (v a).1 ∈ V := by
  refine (D.ex (P := fun v x => (v a).1 ∈ x.1) (D.mem _ _)).congr fun v => ?_
  exact ⟨fun ⟨x, h⟩ => x.2 h, fun h => ⟨⟨V, fun _ h => h⟩, h⟩⟩

/-- The pair of `x` and `y` is in `K`. -/
def Pr (x y K : SubV V) : Prop :=
  ∃ p : SubV V, p.1 ∈ K.1 ∧ ∃ s d : SubV V, (∀ t : SubV V, t.1 ∈ s.1 ↔ t = x) ∧
    (∀ t : SubV V, t.1 ∈ d.1 ↔ (t = x ∨ t = y)) ∧ ∀ t : SubV V, t.1 ∈ p.1 ↔ (t = s ∨ t = d)

theorem D.pr {α : Type} (a b c : α) : D fun v : α → SubV V => Pr (v a) (v b) (v c) :=
  .ex <| (D.mem _ _).and <| .ex <| .ex <| (D.all ((D.mem _ _).iff (.eq _ _))).and <|
    (D.all ((D.mem _ _).iff ((D.eq _ _).or (.eq _ _)))).and <|
    D.all ((D.mem _ _).iff ((D.eq _ _).or (.eq _ _)))

theorem ext' (ht : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) {a b : ZFSet.{0}} (ha : a ⊆ V) (hb : b ⊆ V)
    (h : ∀ t : SubV V, t.1 ∈ a ↔ t.1 ∈ b) : a = b := by
  ext z
  exact ⟨fun hz => (h ⟨z, fun _ h => ht z (ha hz) _ h⟩).1 hz,
    fun hz => (h ⟨z, fun _ h => ht z (hb hz) _ h⟩).2 hz⟩

theorem pr_iff (ht : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hp : ∀ x ∈ V, ∀ y ∈ V, ({x, y} : ZFSet.{0}) ∈ V)
    (x y K : SubV V) (hx : x.1 ∈ V) (hy : y.1 ∈ V) : Pr x y K ↔ ZFSet.pair x.1 y.1 ∈ K.1 := by
  have h1 : ({x.1} : ZFSet.{0}) ∈ V := by simpa using hp _ hx _ hx
  have h2 := hp _ hx _ hy
  have h3 := hp _ h1 _ h2
  constructor
  · rintro ⟨p, hpK, s, d, hs, hd, hq⟩
    have es : s.1 = {x.1} := ext' ht s.2 (fun _ h => ht _ h1 _ h) fun t => by
      rw [hs, ZFSet.mem_singleton, Subtype.ext_iff]
    have ed : d.1 = {x.1, y.1} := ext' ht d.2 (fun _ h => ht _ h2 _ h) fun t => by
      rw [hd, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
    have ep : p.1 = ZFSet.pair x.1 y.1 := ext' ht p.2 (fun _ h => ht _ h3 _ h) fun t => by
      rw [hq, ZFSet.pair, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff, es, ed]
    rwa [← ep]
  · intro h
    refine ⟨⟨_, fun _ h => ht _ h3 _ h⟩, h, ⟨_, fun _ h => ht _ h1 _ h⟩,
      ⟨_, fun _ h => ht _ h2 _ h⟩, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [ZFSet.mem_singleton, Subtype.ext_iff]
    · rw [ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
    · rw [ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

theorem trans (ht : ∀ x ∈ V, ∀ y ∈ x, y ∈ V) (hp : ∀ x ∈ V, ∀ y ∈ V, ({x, y} : ZFSet.{0}) ∈ V)
    {n m : ℕ} (φ : Lpred.BoundedFormula (Fin n) m) :
    ∃ Q : SubV V → (Fin n → SubV V) → (Fin m → SubV V) → Prop,
      (∀ (α : Type) (b : α) (f : Fin n → α) (g : Fin m → α),
        D fun w : α → SubV V => Q (w b) (fun i => w (f i)) (fun i => w (g i))) ∧
      ∀ (B : SubV V) (v : Fin n → SubV V) (xs : Fin m → SubV V) (hv : ∀ i, (v i).1 ∈ V)
        (hx : ∀ i, (xs i).1 ∈ V), Q B v xs ↔
        @Language.BoundedFormula.Realize Lpred (El V) (strP V B.1) (Fin n) m φ
          (fun i => ⟨_, hv i⟩) (fun i => ⟨_, hx i⟩) := by
  have tm : ∀ {m : ℕ} (t : Lpred.Term (Fin n ⊕ Fin m)), ∃ i, t = .var i := by
    intro m t
    cases t with
    | var i => exact ⟨i, rfl⟩
    | func f _ => exact Empty.elim f
  have sw : ∀ {m : ℕ} (α : Type) (f : Fin n → α) (g : Fin m → α) (w : α → SubV V) i,
      Sum.elim (fun i => w (f i)) (fun i => w (g i)) i = w (Sum.elim f g i) := by
    intro m α f g w i
    cases i <;> rfl
  have se : ∀ {m : ℕ} (v : Fin n → SubV V) (xs : Fin m → SubV V) (hv : ∀ i, (v i).1 ∈ V)
      (hx : ∀ i, (xs i).1 ∈ V) i, (Sum.elim (fun i => (⟨_, hv i⟩ : El V)) (fun i => ⟨_, hx i⟩) i).1
        = (Sum.elim v xs i).1 := by
    intro m v xs hv hx i
    cases i <;> rfl
  induction φ with
  | falsum => exact ⟨fun _ _ _ => False, fun _ _ _ _ => D.false, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨a, rfl⟩ := tm t₁
    obtain ⟨b, rfl⟩ := tm t₂
    refine ⟨fun _ v xs => Sum.elim v xs a = Sum.elim v xs b, fun α _ f g => ?_,
      fun B v xs hv hx => ?_⟩
    · simp only [sw]
      exact D.eq _ _
    · beta_reduce
      rw [Subtype.ext_iff, ← se v xs hv hx, ← se v xs hv hx, ← Subtype.ext_iff]
      exact Iff.rfl
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨a, ha⟩ := tm (ts 0)
      obtain ⟨b, hb⟩ := tm (ts 1)
      refine ⟨fun _ v xs => (Sum.elim v xs a).1 ∈ (Sum.elim v xs b).1, fun α _ f g => ?_,
        fun B v xs hv hx => ?_⟩
      · simp only [sw]
        exact D.mem _ _
      · letI := strP V B.1
        let r : Fin n ⊕ Fin _ → El V := Sum.elim (fun i => ⟨_, hv i⟩) (fun i => ⟨_, hx i⟩)
        change (Sum.elim v xs a).1 ∈ (Sum.elim v xs b).1 ↔
          (Language.Term.realize r (ts 0)).1 ∈ (Language.Term.realize r (ts 1)).1
        rw [← se v xs hv hx, ← se v xs hv hx, ha, hb]
        exact Iff.rfl
    | pred =>
      obtain ⟨a, ha⟩ := tm (ts 0)
      refine ⟨fun B v xs => (Sum.elim v xs a).1 ∈ B.1, fun α _ f g => ?_,
        fun B v xs hv hx => ?_⟩
      · simp only [sw]
        exact D.mem _ _
      · letI := strP V B.1
        let r : Fin n ⊕ Fin _ → El V := Sum.elim (fun i => ⟨_, hv i⟩) (fun i => ⟨_, hx i⟩)
        change (Sum.elim v xs a).1 ∈ B.1 ↔ (Language.Term.realize r (ts 0)).1 ∈ B.1
        rw [← se v xs hv hx, ha]
        exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, h₁, e₁⟩ := ih₁
    obtain ⟨Q₂, h₂, e₂⟩ := ih₂
    exact ⟨fun B v xs => Q₁ B v xs → Q₂ B v xs, fun α b f g => (h₁ α b f g).imp (h₂ α b f g),
      fun B v xs hv hx => imp_congr (e₁ B v xs hv hx) (e₂ B v xs hv hx)⟩
  | @all m ψ ih =>
    obtain ⟨Q, h, e⟩ := ih
    refine ⟨fun B v xs => ∀ x : SubV V, x.1 ∈ V → Q B v (Fin.snoc (α := fun _ => SubV V) xs x),
      fun α b f g => ?_, fun B v xs hv hx => ?_⟩
    · refine D.all ((D.inV hp _).imp ((h _ (.inl b) (fun i => .inl (f i))
        (Fin.snoc (α := fun _ => α ⊕ Unit) (fun i => .inl (g i)) (.inr ()))).congr fun w => ?_))
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · have key : ∀ (x : SubV V) (hxV : x.1 ∈ V), Q B v (Fin.snoc (α := fun _ => SubV V) xs x) ↔
          @Language.BoundedFormula.Realize Lpred (El V) (strP V B.1) (Fin n) (m+1) ψ
          (fun i => ⟨_, hv i⟩) (Fin.snoc (α := fun _ => El V) (fun i => ⟨_, hx i⟩) ⟨x.1, hxV⟩) := by
        intro x hxV
        have hs : ∀ i, (Fin.snoc (α := fun _ => SubV V) xs x i).1 ∈ V := by
          intro i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using hxV
          · simpa using hx i
        rw [e B v _ hv hs]
        refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      constructor
      · intro H x
        exact (key ⟨x.1, fun _ h => ht _ x.2 _ h⟩ x.2).1 (H _ x.2)
      · intro H x hxV
        exact (key x hxV).2 (H ⟨x.1, hxV⟩)

end OMA_Helpers

open FirstOrder OMA.S_mo_378618 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_378618.main := by
  intro V ht hp j κ hκ hκj u hu hju hfix A n Φ
  have tr : ∀ φ : Lpred.Formula (Fin n), ∃ T : SubV V → (Fin n → SubV V) → Prop,
      (∀ (α : Type) (b : α) (f : Fin n → α), D fun w : α → SubV V => T (w b) (fun i => w (f i))) ∧
      ∀ (B : SubV V) (v : Fin n → SubV V) (hv : ∀ i, (v i).1 ∈ V),
        T B v ↔ SatP V B.1 φ (fun i => ⟨_, hv i⟩) := by
    intro φ
    obtain ⟨Q, h, e⟩ := OMA_Helpers.trans ht hp φ
    refine ⟨fun B v => Q B v (fun i => i.elim0), fun α b f => ?_, fun B v hv => ?_⟩
    · refine (h α b f (fun i => i.elim0)).congr fun w => ?_
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
    · refine (e B v _ hv (fun i => i.elim0)).trans ?_
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
  choose T hT eT using tr
  let S : (Fin 3 → SubV V) → Prop := fun w => ∃ B K : SubV V,
    (∀ x : SubV V, x.1 ∈ V → ∃ y : SubV V, y.1 ∈ V ∧ Pr x y K) ∧
    (∀ x y z : SubV V, x.1 ∈ V → y.1 ∈ V → z.1 ∈ V → Pr x y K → Pr x z K → y = z) ∧
    (∀ φ : Φ, ∀ v v' : Fin n → SubV V, (∀ i, (v i).1 ∈ V) → (∀ i, (v' i).1 ∈ V) →
      (∀ i, Pr (v i) (v' i) K) → (T φ.1 B v ↔ T φ.1 (w 0) v')) ∧
    Pr (w 2) (w 2) K ∧ (∀ x : SubV V, x.1 ∈ (w 2).1 → Pr x x K) ∧
    ∃ ξ η : SubV V, ξ.1 ∈ (w 1).1 ∧ ξ.1 ∈ V ∧ η.1 ∈ V ∧ Pr ξ η K ∧ ξ.1 ∈ η.1
  have hS : D S := by
    refine .ex <| .ex <| .and ?_ <| .and ?_ <| .and ?_ <| .and (.pr _ _ _) <| .and ?_ ?_
    · exact .all <| (D.inV hp _).imp <| .ex <| (D.inV hp _).and (.pr _ _ _)
    · exact .all <| .all <| .all <| (D.inV hp _).imp <| (D.inV hp _).imp <| (D.inV hp _).imp <|
        (D.pr _ _ _).imp <| (D.pr _ _ _).imp (.eq _ _)
    · refine D.fin fun φ => .alls <| .alls <| (D.fin fun i => D.inV hp _).imp <|
        (D.fin fun i => D.inV hp _).imp <| (D.fin fun i => D.pr _ _ _).imp <|
        (hT φ.1 _ _ _).iff (hT φ.1 _ _ _)
    · exact .all <| (D.mem _ _).imp (.pr _ _ _)
    · exact .ex <| .ex <| (D.mem _ _).and <| (D.inV hp _).and <| (D.inV hp _).and <|
        (D.pr _ _ _).and (.mem _ _)
  have jV : ∀ x : SubV V, x.1 ∈ V → (j x).1 ∈ V := fun x hx =>
    ((D.inV hp (0 : Fin 1)).elem j (fun _ => x)).2 hx
  have key : S (fun i => j (![A, κ, u] i)) := by
    obtain ⟨K, memK⟩ : ∃ K : SubV V, ∀ p, p ∈ K.1 ↔
        p ∈ V ∧ ∃ x : SubV V, p = ZFSet.pair x.1 (j x).1 :=
      ⟨⟨ZFSet.sep (fun p => ∃ x : SubV V, p = ZFSet.pair x.1 (j x).1) V,
        fun _ h => (ZFSet.mem_sep.1 h).1⟩, fun _ => by simp only [ZFSet.mem_sep]⟩
    have hK : ∀ x y : SubV V, x.1 ∈ V → y.1 ∈ V → (Pr x y K ↔ y = j x) := by
      intro x y hx hy
      rw [pr_iff ht hp x y K hx hy, memK]
      constructor
      · rintro ⟨-, z, hz⟩
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hz
        rw [Subtype.ext h1]
        exact Subtype.ext h2
      · rintro rfl
        refine ⟨?_, x, rfl⟩
        have h1 : ({x.1} : ZFSet.{0}) ∈ V := by simpa using hp _ hx _ hx
        exact hp _ h1 _ (hp _ hx _ hy)
    refine ⟨A, K, ?_, ?_, ?_, ?_, ?_, κ, j κ, hκj, hκ, jV κ hκ, (hK _ _ hκ (jV κ hκ)).2 rfl, hκj⟩
    · exact fun x hx => ⟨j x, jV x hx, (hK _ _ hx (jV x hx)).2 rfl⟩
    · intro x y z hx hy hz h1 h2
      rw [(hK _ _ hx hy).1 h1, (hK _ _ hx hz).1 h2]
    · intro φ v v' hv hv' h
      have : v' = fun i => j (v i) := funext fun i => (hK _ _ (hv i) (hv' i)).1 (h i)
      subst this
      exact ((hT φ.1 (Option (Fin n)) none some).elem j (fun o => o.elim A v)).symm
    · change Pr (j u) (j u) K
      rw [hju]
      exact (hK _ _ hu hu).2 hju.symm
    · intro x hx
      change x.1 ∈ (j u).1 at hx
      rw [hju] at hx
      have := ht _ hu _ hx
      exact (hK _ _ this this).2 (hfix x hx).symm
  obtain ⟨B, K, h1, h2, h3, h4, h5, ξ, η, h6, h7, h8, h9, h10⟩ := (hS.elem j _).1 key
  change Pr u u K at h4
  change ∀ x : SubV V, x.1 ∈ u.1 → Pr x x K at h5
  let up : El V → SubV V := fun x => ⟨x.1, fun _ h => ht _ x.2 _ h⟩
  choose k hk hkK using fun x : El V => h1 (up x) x.2
  refine ⟨B, fun x => ⟨(k x).1, hk x⟩, ?_, ?_, ?_, ⟨ξ.1, h7⟩, h6, ?_⟩
  · intro φ hφ v
    have := h3 ⟨φ, hφ⟩ (fun i => up (v i)) (fun i => k (v i)) (fun i => (v i).2)
      (fun i => hk _) (fun i => hkK _)
    rw [eT φ B _ (fun i => (v i).2)] at this
    exact this.trans (eT φ A _ (fun i => hk _))
  · have := h2 u _ u hu (hk _) hu (hkK ⟨u.1, hu⟩) h4
    apply Subtype.ext
    exact congrArg (fun z : SubV V => z.1) this
  · intro x hx
    have := h2 (up x) _ (up x) x.2 (hk _) x.2 (hkK x) (h5 (up x) hx)
    apply Subtype.ext
    exact congrArg (fun z : SubV V => z.1) this
  · have := h2 ξ _ η h7 (hk _) h8 (hkK ⟨ξ.1, h7⟩) h9
    change ξ.1 ∈ (k ⟨ξ.1, h7⟩).1
    rw [this]
    exact h10
