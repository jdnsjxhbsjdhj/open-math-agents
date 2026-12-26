import OMAStatements.S_mo_263275

open OMA.S_mo_263275 Cardinal FirstOrder

universe u

namespace WorldlyProof

open ZFSet in
/-- `R` is first order definable over `(U, ∈)`. -/
def Dfn (U : ZFSet.{u}) {α : Type} (R : (α → Dom U) → Prop) : Prop :=
  ∃ φ : LSet.Formula α, ∀ v, φ.Realize v ↔ R v

section Dfn
variable {U : ZFSet.{u}} {α β : Type}

theorem Dfn.congr {R S : (α → Dom U) → Prop} (h : Dfn U R) (hRS : ∀ v, R v ↔ S v) :
    Dfn U S := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (hRS v)⟩

/-- The membership symbol. -/
def memSym : LSet.Relations 2 := SetRel.mem

theorem Dfn.mem (i j : α) : Dfn U (fun w : α → Dom U => (w i).1 ∈ (w j).1) :=
  ⟨FirstOrder.Language.Relations.formula₂ memSym (.var i) (.var j), fun _ =>
    FirstOrder.Language.Formula.realize_rel₂.trans Iff.rfl⟩

theorem Dfn.eq (i j : α) : Dfn U (fun w : α → Dom U => w i = w j) :=
  ⟨FirstOrder.Language.Term.equal (.var i) (.var j), fun _ =>
    FirstOrder.Language.Formula.realize_equal.trans Iff.rfl⟩

theorem Dfn.not {R : (α → Dom U) → Prop} (h : Dfn U R) : Dfn U (fun w => ¬ R w) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨FirstOrder.Language.BoundedFormula.not φ, fun v => not_congr (hφ v)⟩

theorem Dfn.imp {R S : (α → Dom U) → Prop} (h : Dfn U R) (h' : Dfn U S) :
    Dfn U (fun w => R w → S w) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨FirstOrder.Language.BoundedFormula.imp φ ψ, fun v =>
    FirstOrder.Language.Formula.realize_imp.trans (imp_congr (hφ v) (hψ v))⟩

theorem Dfn.and {R S : (α → Dom U) → Prop} (h : Dfn U R) (h' : Dfn U S) :
    Dfn U (fun w => R w ∧ S w) :=
  (h.imp h'.not).not.congr fun v => by tauto

theorem Dfn.or {R S : (α → Dom U) → Prop} (h : Dfn U R) (h' : Dfn U S) :
    Dfn U (fun w => R w ∨ S w) :=
  (h.not.imp h').congr fun v => by tauto

theorem Dfn.iff {R S : (α → Dom U) → Prop} (h : Dfn U R) (h' : Dfn U S) :
    Dfn U (fun w => (R w ↔ S w)) :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto

theorem Dfn.sub {R : (α → Dom U) → Prop} (h : Dfn U R) (g : α → β) :
    Dfn U (fun w : β → Dom U => R (fun i => w (g i))) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel g, fun v => FirstOrder.Language.Formula.realize_relabel.trans (hφ _)⟩

theorem Dfn.allFin {γ : Type} [Finite γ] {R : (γ → Dom U) → (α → Dom U) → Prop}
    (h : Dfn U (fun w : α ⊕ γ → Dom U => R (fun i => w (.inr i)) (fun a => w (.inl a)))) :
    Dfn U (fun v => ∀ x, R x v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iAlls γ, fun v => FirstOrder.Language.Formula.realize_iAlls.trans
    (forall_congr' fun x => hφ _)⟩

theorem Dfn.all {R : Dom U → (α → Dom U) → Prop}
    (h : Dfn U (fun w : Option α → Dom U => R (w none) (fun a => w (some a)))) :
    Dfn U (fun v => ∀ x, R x v) := by
  have h1 : Dfn U (fun v => ∀ x : Unit → Dom U, R (x ()) v) :=
    Dfn.allFin (h.sub (fun o : Option α => o.elim (Sum.inr ()) Sum.inl))
  exact h1.congr fun v => ⟨fun h x => h fun _ => x, fun h x => h _⟩

theorem Dfn.ex {R : Dom U → (α → Dom U) → Prop}
    (h : Dfn U (fun w : Option α → Dom U => R (w none) (fun a => w (some a)))) :
    Dfn U (fun v => ∃ x, R x v) :=
  (Dfn.all (R := fun x v => ¬ R x v) h.not).not.congr fun v => by push Not; rfl

theorem Dfn.allIdx {γ : Type} [Finite γ] {R : γ → (α → Dom U) → Prop}
    (h : ∀ i, Dfn U (R i)) : Dfn U (fun v => ∀ i, R i v) := by
  choose φ hφ using h
  exact ⟨FirstOrder.Language.Formula.iInf φ, fun v => FirstOrder.Language.Formula.realize_iInf.trans
    (forall_congr' fun i => hφ i v)⟩

/-- Replacement for definable relations. -/
theorem repl (h : ModelsZFC U) [Finite α] (R : Dom U → Dom U → (α → Dom U) → Prop)
    (hR : Dfn U (fun w : Option (Option α) → Dom U =>
      R (w (some none)) (w none) (fun a => w (some (some a)))))
    (p : α → Dom U) (a : Dom U) (hf : ∀ x y y', R x y p → R x y' p → y = y') :
    ∃ b : Dom U, ∀ y : Dom U, y.1 ∈ b.1 ↔ ∃ x : Dom U, x.1 ∈ a.1 ∧ R x y p := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨φ, hφ⟩ := hR
  let g : Option (Option α) → Option (Option (Fin n)) := Option.map (Option.map e)
  have key : ∀ x y, (φ.relabel g).Realize
      (fun o => o.elim y fun o' => o'.elim x (p ∘ e.symm)) ↔ R x y p := by
    intro x y
    rw [FirstOrder.Language.Formula.realize_relabel, hφ]
    simp [g, Function.comp_def]
  obtain ⟨b, hb⟩ := h.replacement n (φ.relabel g) (p ∘ e.symm) a (fun x y y' h1 h2 =>
    hf x y y' ((key _ _).1 h1) ((key _ _).1 h2))
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right' (key _ _))⟩

end Dfn

open ZFSet

section Rank
variable {κ : Ordinal.{u}}

theorem dom_rank (x : Dom (V_ κ)) : rank x.1 < κ := mem_vonNeumann.1 x.2

theorem dom_mem {x y : ZFSet.{u}} (hx : x ∈ V_ κ) (hy : y ∈ x) : y ∈ V_ κ :=
  isTransitive_vonNeumann κ x hx hy

theorem worldly_limit (h : Worldly κ) : Order.IsSuccLimit κ := by
  obtain ⟨w, -⟩ := h.infinity
  have h0 : 0 < κ := lt_of_le_of_lt zero_le (dom_rank w)
  refine ⟨fun hm => (hm zero_le).not_gt h0, fun b hb => ?_⟩
  let x : Dom (V_ κ) := ⟨V_ b, vonNeumann_mem_of_lt hb.lt⟩
  obtain ⟨z, hz⟩ := h.pairing x x
  have h1 := rank_lt_of_mem ((hz x).2 (Or.inl rfl))
  simp only [x, rank_vonNeumann] at h1
  exact hb.2 h1 (dom_rank z)

/-- `z` is a level of the cumulative hierarchy, expressed without ordinals. -/
def Lev (U : ZFSet.{u}) (z : Dom U) : Prop :=
  ∃ h : Dom U, (∀ a : Dom U, a.1 ∈ h.1 → ∀ y : Dom U, y.1 ∈ a.1 ↔
      ∃ b : Dom U, b.1 ∈ h.1 ∧ b.1 ∈ a.1 ∧ (y.1 ∈ b.1 ∨ ∀ t : Dom U, t.1 ∈ y.1 → t.1 ∈ b.1)) ∧
    ∀ y : Dom U, y.1 ∈ z.1 ↔
      ∃ b : Dom U, b.1 ∈ h.1 ∧ (y.1 ∈ b.1 ∨ ∀ t : Dom U, t.1 ∈ y.1 → t.1 ∈ b.1)

theorem Dfn.lev {U : ZFSet.{u}} {α : Type} (i : α) :
    Dfn U (fun w : α → Dom U => Lev U (w i)) := by
  unfold Lev
  refine Dfn.ex (Dfn.and (Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.all (Dfn.iff (Dfn.mem _ _)
    (Dfn.ex (Dfn.and (Dfn.mem _ _) (Dfn.and (Dfn.mem _ _) (Dfn.or (Dfn.mem _ _)
      (Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.mem _ _))))))))))) (Dfn.all (Dfn.iff (Dfn.mem _ _)
    (Dfn.ex (Dfn.and (Dfn.mem _ _) (Dfn.or (Dfn.mem _ _)
      (Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.mem _ _)))))))))

theorem lev_aux {z : ZFSet.{u}} (hz : z ∈ V_ κ) (S : Set ZFSet.{u})
    (hS : ∀ b ∈ S, b = V_ (rank b))
    (h : ∀ y ∈ V_ κ, y ∈ z ↔ ∃ b ∈ S, y ∈ b ∨ y ⊆ b) : z = V_ (rank z) := by
  ext y
  rw [mem_vonNeumann]
  refine ⟨rank_lt_of_mem, fun hy => ?_⟩
  have hyκ : y ∈ V_ κ := mem_vonNeumann.2 (hy.trans (mem_vonNeumann.1 hz))
  obtain ⟨y', hy', hle⟩ := lt_rank_iff.1 hy
  obtain ⟨b, hb, h1⟩ := (h y' (dom_mem hz hy')).1 hy'
  have h2 : rank y' ≤ rank b := by
    rcases h1 with h1 | h1
    · exact (rank_lt_of_mem h1).le
    · exact rank_mono h1
  refine (h y hyκ).2 ⟨b, hb, Or.inr ?_⟩
  rw [hS b hb, subset_vonNeumann]
  exact hle.trans h2

theorem sub_iff {y b : ZFSet.{u}} (hy : y ∈ V_ κ) :
    (∀ t : Dom (V_ κ), t.1 ∈ y → t.1 ∈ b) ↔ y ⊆ b :=
  ⟨fun h t ht => h ⟨t, dom_mem hy ht⟩ ht, fun h _ ht => h ht⟩

theorem lev_mp {z : Dom (V_ κ)} (hz : Lev _ z) : z.1 = V_ (rank z.1) := by
  obtain ⟨h, h1, h2⟩ := hz
  have h3 : ∀ a : ZFSet.{u}, a ∈ h.1 → a = V_ (rank a) := by
    intro a
    induction a using ZFSet.inductionOn with
    | h a ih =>
    intro ha
    have haκ := dom_mem h.2 ha
    refine lev_aux haκ {b | b ∈ h.1 ∧ b ∈ a} (fun b hb => ih b hb.2 hb.1) fun y hy => ?_
    refine (h1 ⟨a, haκ⟩ ha ⟨y, hy⟩).trans ⟨?_, ?_⟩
    · rintro ⟨b, hb1, hb2, hb3⟩
      exact ⟨b.1, ⟨hb1, hb2⟩, hb3.imp_right (sub_iff hy).1⟩
    · rintro ⟨b, ⟨hb1, hb2⟩, hb3⟩
      exact ⟨⟨b, dom_mem h.2 hb1⟩, hb1, hb2, hb3.imp_right (sub_iff hy).2⟩
  refine lev_aux z.2 {b | b ∈ h.1} h3 fun y hy => (h2 ⟨y, hy⟩).trans ⟨?_, ?_⟩
  · rintro ⟨b, hb1, hb3⟩
    exact ⟨b.1, hb1, hb3.imp_right (sub_iff hy).1⟩
  · rintro ⟨b, hb1, hb3⟩
    exact ⟨⟨b, dom_mem h.2 hb1⟩, hb1, hb3.imp_right (sub_iff hy).2⟩

theorem lev_V {β : Ordinal.{u}} (hβ : β < κ) :
    Lev (V_ κ) ⟨V_ β, vonNeumann_mem_of_lt hβ⟩ := by
  let h : ZFSet.{u} := ZFSet.sep (fun x => x = V_ (rank x)) (V_ β)
  have hh : h ∈ V_ κ := mem_vonNeumann_of_subset (ZFSet.sep_subset) (vonNeumann_mem_of_lt hβ)
  have mh : ∀ {x}, x ∈ h ↔ x ∈ V_ β ∧ x = V_ (rank x) := ZFSet.mem_sep
  have hle : ∀ y b : ZFSet.{u}, (y ∈ b ∨ y ⊆ b) → rank y ≤ rank b := fun y b h => by
    rcases h with h | h
    · exact (rank_lt_of_mem h).le
    · exact rank_mono h
  refine ⟨⟨h, hh⟩, ?_, ?_⟩
  · intro a ha y
    obtain ⟨ha1, ha2⟩ := mh.1 ha
    constructor
    · intro hy
      have hyr := rank_lt_of_mem hy
      have hb : V_ (rank y.1) ∈ V_ κ := vonNeumann_mem_of_lt (dom_rank y)
      refine ⟨⟨_, hb⟩, mh.2 ⟨?_, by simp⟩, ?_, Or.inr ((sub_iff y.2).2 (subset_vonNeumann_self _))⟩
      · exact vonNeumann_mem_of_lt (hyr.trans (mem_vonNeumann.1 ha1))
      · show V_ (rank y.1) ∈ a.1
        rw [ha2]
        exact vonNeumann_mem_of_lt hyr
    · rintro ⟨b, -, hb, h1⟩
      rw [ha2, mem_vonNeumann]
      exact (hle _ _ (h1.imp_right (sub_iff y.2).1)).trans_lt (rank_lt_of_mem hb)
  · intro y
    constructor
    · intro hy
      have hyr : rank y.1 < β := mem_vonNeumann.1 hy
      have hb : V_ (rank y.1) ∈ V_ κ := vonNeumann_mem_of_lt (dom_rank y)
      exact ⟨⟨_, hb⟩, mh.2 ⟨vonNeumann_mem_of_lt hyr, by simp⟩,
        Or.inr ((sub_iff y.2).2 (subset_vonNeumann_self _))⟩
    · rintro ⟨b, hb, h1⟩
      show y.1 ∈ V_ β
      rw [mem_vonNeumann]
      exact (hle _ _ (h1.imp_right (sub_iff y.2).1)).trans_lt (mem_vonNeumann.1 (mh.1 hb).1)

/-- Collection for definable relations, with a level as the bound. -/
theorem coll (h : Worldly κ) {α : Type} [Finite α]
    (R : Dom (V_ κ) → Dom (V_ κ) → (α → Dom (V_ κ)) → Prop)
    (hR : Dfn (V_ κ) (fun w : Option (Option α) → Dom (V_ κ) =>
      R (w (some none)) (w none) (fun a => w (some (some a)))))
    (p : α → Dom (V_ κ)) (a : Dom (V_ κ)) :
    ∃ β < κ, ∀ x : Dom (V_ κ), x.1 ∈ a.1 → (∃ y, R x y p) → ∃ y, y.1 ∈ V_ β ∧ R x y p := by
  have hlim := worldly_limit h
  let T : Dom (V_ κ) → Dom (V_ κ) → (α → Dom (V_ κ)) → Prop := fun x z q =>
    Lev _ z ∧ (∃ y : Dom (V_ κ), y.1 ∈ z.1 ∧ R x y q) ∧
      ∀ s : Dom (V_ κ), s.1 ∈ z.1 → Lev _ s → ∀ y : Dom (V_ κ), y.1 ∈ s.1 → ¬ R x y q
  have hT : Dfn (V_ κ) (fun w : Option (Option α) → Dom (V_ κ) =>
      T (w (some none)) (w none) (fun a => w (some (some a)))) := by
    refine Dfn.and (Dfn.lev _) (Dfn.and (Dfn.ex (Dfn.and (Dfn.mem _ _) ?_))
      (Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.imp (Dfn.lev _) (Dfn.all
        (Dfn.imp (Dfn.mem _ _) (Dfn.not ?_)))))))
    · exact hR.sub (fun o : Option (Option α) => match o with
        | none => (none : Option (Option (Option α)))
        | some none => some (some none)
        | some (some a) => some (some (some a)))
    · exact hR.sub (fun o : Option (Option α) => match o with
        | none => (none : Option (Option (Option (Option α))))
        | some none => some (some (some none))
        | some (some a) => some (some (some (some a))))
  have hmin : ∀ x z z', T x z p → T x z' p → ¬ rank z.1 < rank z'.1 := by
    rintro x z z' ⟨h1, ⟨y, hy, hxy⟩, -⟩ ⟨h2, -, h3⟩ hlt
    refine h3 z ?_ h1 y hy hxy
    rw [lev_mp h2, mem_vonNeumann]
    exact hlt
  obtain ⟨b, hb⟩ := repl h T hT p a (fun x z z' h1 h2 => by
    have h3 := le_antisymm (not_lt.1 (hmin x z' z h2 h1)) (not_lt.1 (hmin x z z' h1 h2))
    apply Subtype.ext
    rw [lev_mp h1.1, lev_mp h2.1, h3])
  refine ⟨rank b.1, dom_rank b, fun x hx ⟨y, hy⟩ => ?_⟩
  let W : Set Ordinal.{u} := {γ | ∃ y : Dom (V_ κ), y.1 ∈ V_ γ ∧ R x y p}
  have hW : rank y.1 + 1 ∈ W := ⟨y, mem_vonNeumann.2 (Order.lt_add_one_iff.2 le_rfl), hy⟩
  have hγ : sInf W ∈ W := csInf_mem ⟨_, hW⟩
  have hγκ : sInf W < κ := (csInf_le' hW).trans_lt (hlim.add_one_lt (dom_rank y))
  obtain ⟨y0, hy0, hxy0⟩ := hγ
  have hz : T x ⟨V_ (sInf W), vonNeumann_mem_of_lt hγκ⟩ p := by
    refine ⟨lev_V hγκ, ⟨y0, hy0, hxy0⟩, fun s hs hsl y' hy' hxy' => ?_⟩
    have h1 : rank s.1 < sInf W := mem_vonNeumann.1 hs
    refine notMem_of_lt_csInf' h1 ⟨y', ?_, hxy'⟩
    rw [← lev_mp hsl]
    exact hy'
  have h2 := rank_lt_of_mem ((hb _).2 ⟨x, hx, hz⟩)
  refine ⟨y0, mem_vonNeumann.2 (lt_trans ?_ h2), hxy0⟩
  exact rank_lt_of_mem hy0

/-- Collection for definable relations between tuples and points. -/
theorem multi (h : Worldly κ) (n : ℕ) : ∀ {α : Type} [Finite α]
    (R : (Fin n → Dom (V_ κ)) → Dom (V_ κ) → (α → Dom (V_ κ)) → Prop),
    Dfn (V_ κ) (fun w : Option α ⊕ Fin n → Dom (V_ κ) =>
      R (fun i => w (.inr i)) (w (.inl none)) (fun a => w (.inl (some a)))) →
    ∀ (p : α → Dom (V_ κ)) (a : Dom (V_ κ)),
    ∃ β < κ, ∀ x : Fin n → Dom (V_ κ), (∀ i, (x i).1 ∈ a.1) → (∃ y, R x y p) →
      ∃ y, y.1 ∈ V_ β ∧ R x y p := by
  have hlim := worldly_limit h
  induction n with
  | zero =>
    intro α _ R _ p a
    by_cases hy : ∃ y, R default y p
    · obtain ⟨y, hy⟩ := hy
      refine ⟨rank y.1 + 1, hlim.add_one_lt (dom_rank y), fun x _ _ => ⟨y, ?_, ?_⟩⟩
      · exact mem_vonNeumann.2 (Order.lt_add_one_iff.2 le_rfl)
      · rwa [Subsingleton.elim x default]
    · refine ⟨0, pos_iff_ne_zero.2 hlim.ne_bot, fun x _ hx => absurd ?_ hy⟩
      rwa [Subsingleton.elim x default] at hx
  | succ n ih =>
    intro α _ R hR p a
    -- `B x0 b`: the set `b` contains witnesses for all tuples starting with `x0`
    let B : Dom (V_ κ) → Dom (V_ κ) → (Option α → Dom (V_ κ)) → Prop := fun x0 b q =>
      ∀ x : Fin n → Dom (V_ κ), (∀ i, (x i).1 ∈ (q none).1) →
        (∃ y, R (Fin.cons x0 x) y (fun a => q (some a))) →
        ∃ y : Dom (V_ κ), y.1 ∈ b.1 ∧ R (Fin.cons x0 x) y (fun a => q (some a))
    have hcons : ∀ {γ : Type} (w : γ → Dom (V_ κ)) (c : γ) (d : Fin n → γ),
        (fun i => w ((Fin.cons c d : Fin (n + 1) → γ) i)) =
          (Fin.cons (w c) (fun i => w (d i)) : Fin (n + 1) → Dom (V_ κ)) := by
      intro γ w c d
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    have hB : Dfn (V_ κ) (fun w : Option (Option (Option α)) → Dom (V_ κ) =>
        B (w (some none)) (w none) (fun a => w (some (some a)))) := by
      refine Dfn.allFin (Dfn.imp (Dfn.allIdx fun i => Dfn.mem _ _)
        (Dfn.imp (Dfn.ex ?_) (Dfn.ex (Dfn.and (Dfn.mem _ _) ?_))))
      all_goals
        refine (hR.sub (fun o : Option α ⊕ Fin (n + 1) => match o with
          | .inl none => (none : Option (Option (Option (Option α)) ⊕ Fin n))
          | .inl (some a) => some (.inl (some (some (some a))))
          | .inr i => (Fin.cons (some (.inl (some none))) (fun j => some (.inr j)) :
              Fin (n + 1) → Option (Option (Option (Option α)) ⊕ Fin n)) i)).congr fun w => ?_
        simp only [hcons]
    obtain ⟨β, hβ, h1⟩ := coll h B hB (fun o => o.elim a p) a
    refine ⟨β, hβ, fun x hx hy => ?_⟩
    have hex : ∃ b, B (x 0) b (fun o => o.elim a p) := by
      have hR' : Dfn (V_ κ) (fun w : Option (Option α) ⊕ Fin n → Dom (V_ κ) =>
          R (Fin.cons (w (.inl (some none))) (fun i => w (.inr i))) (w (.inl none))
            (fun a => w (.inl (some (some a))))) := by
        refine (hR.sub (fun o : Option α ⊕ Fin (n + 1) => match o with
          | .inl none => (.inl none : Option (Option α) ⊕ Fin n)
          | .inl (some a) => .inl (some (some a))
          | .inr i => (Fin.cons (.inl (some none)) (fun j => .inr j) :
              Fin (n + 1) → Option (Option α) ⊕ Fin n) i)).congr fun w => ?_
        simp only [hcons]
      obtain ⟨β0, hβ0, h2⟩ := ih (α := Option α)
        (fun x' y q => R (Fin.cons (q none) x') y (fun a => q (some a))) hR'
        (fun o => o.elim (x 0) p) a
      exact ⟨⟨V_ β0, vonNeumann_mem_of_lt hβ0⟩, fun x' hx' hy' => h2 x' hx' hy'⟩
    obtain ⟨b, hb, hBb⟩ := h1 (x 0) (hx 0) hex
    have hx' : (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → Dom (V_ κ)) = x := Fin.cons_self_tail x
    have h3 := hBb (Fin.tail x) (fun i => hx i.succ)
    simp only [hx'] at h3
    obtain ⟨y, hy1, hy2⟩ := h3 hy
    exact ⟨y, mem_vonNeumann.2 ((rank_lt_of_mem hy1).trans (mem_vonNeumann.1 hb)), hy2⟩

/-- Witnesses for one formula with parameters in `V_ a` are found below some `β < κ`. -/
theorem bound (h : Worldly κ) (n : ℕ) (φ : LSet.Formula (Option (Fin n))) (a : Ordinal.{u})
    (ha : a < κ) : ∃ β < κ, ∀ x : Fin n → Dom (V_ κ), (∀ i, (x i).1 ∈ V_ a) →
      (∃ y, φ.Realize (fun o => o.elim y x)) →
      ∃ y, y.1 ∈ V_ β ∧ φ.Realize (fun o => o.elim y x) := by
  refine multi h n (α := Empty) (fun x y _ => φ.Realize (fun o => o.elim y x)) ?_
    (fun e => e.elim) ⟨V_ a, vonNeumann_mem_of_lt ha⟩
  refine (Dfn.sub ⟨φ, fun v => Iff.rfl⟩ (fun o : Option (Fin n) =>
    (o.elim (.inl none) .inr : Option Empty ⊕ Fin n))).congr fun w => ?_
  have : (fun i : Option (Fin n) => w (i.elim (.inl none) .inr)) =
      fun o => o.elim (w (.inl none)) fun i => w (.inr i) := by
    funext o; cases o <;> rfl
  rw [this]

end Rank

instance : Countable (Σ n, LSet.Formula (Option (Fin n))) := by
  have h1 : ∀ n, Countable (SetRel n) := fun n =>
    ⟨fun _ => 0, by rintro ⟨⟩ ⟨⟩ _; rfl⟩
  have h2 : Countable LSet.Symbols := by
    have h3 : Countable (Σ l, LSet.Functions l) := by
      have : ∀ l, Countable (LSet.Functions l) := fun l => (inferInstance : Countable Empty)
      infer_instance
    have h4 : Countable (Σ l, LSet.Relations l) := by
      have : ∀ l, Countable (LSet.Relations l) := h1
      infer_instance
    infer_instance
  have : ∀ n, Countable (LSet.Formula (Option (Fin n))) := by
    intro n
    have h5 : Countable (Σ m, LSet.BoundedFormula (Option (Fin n)) m) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      refine FirstOrder.Language.BoundedFormula.card_le.trans (max_le le_rfl ?_)
      have h6 : LSet.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 h2
      refine Cardinal.add_le_aleph0.2 ⟨?_, ?_⟩
      · rw [Cardinal.lift_le_aleph0]
        exact Cardinal.mk_le_aleph0_iff.2 inferInstance
      · rwa [Cardinal.lift_le_aleph0]
    exact Function.Injective.countable (f := fun φ : LSet.Formula (Option (Fin n)) =>
      (⟨0, φ⟩ : Σ m, LSet.BoundedFormula (Option (Fin n)) m)) (fun a b hab => by simpa using hab)
  infer_instance

section Club
variable {κ : Ordinal.{u}}

theorem ctbl_sup (hκ : ℵ₀ < κ.cof) {ι : Type} [Countable ι] (g : ι → Ordinal.{u})
    (hg : ∀ i, g i < κ) : ∃ δ < κ, ∀ i, g i ≤ δ := by
  refine ⟨⨆ i, g i, Ordinal.lift_iSup_lt_of_lt_cof ?_ hg, fun i => Ordinal.le_iSup g i⟩
  have h1 : #ι ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 inferInstance
  have h2 : Cardinal.lift.{u} #ι ≤ ℵ₀ := by rwa [Cardinal.lift_le_aleph0]
  simpa using h2.trans_lt hκ

/-- Closure points of the witness bounds for all formulas. -/
def ClosePt (κ ρ θ : Ordinal.{u}) : Prop :=
  θ < κ ∧ ρ < θ ∧ (∀ a < θ, a + 1 < θ) ∧ ∀ s : Σ n, LSet.Formula (Option (Fin n)), ∀ a < θ,
    ∃ b < θ, ∀ x : Fin s.1 → Dom (V_ κ), (∀ i, (x i).1 ∈ V_ a) →
      (∃ y, s.2.Realize (fun o => o.elim y x)) →
      ∃ y, y.1 ∈ V_ b ∧ s.2.Realize (fun o => o.elim y x)

theorem close_club (h : Worldly κ) (hκ : ℵ₀ < κ.cof) (ρ : Ordinal.{u}) (hρ : ρ < κ) :
    ClubIn {θ | ClosePt κ ρ θ} κ := by
  have hlim := worldly_limit h
  refine ⟨fun θ hθ => hθ.1, ?_, ?_⟩
  · have hb := fun (s : Σ n, LSet.Formula (Option (Fin n))) a ha => bound h s.1 s.2 a ha
    choose! f hf1 hf2 using hb
    have hF : ∀ a < κ, ∃ δ < κ, ∀ s, f s a ≤ δ := fun a ha =>
      ctbl_sup hκ (fun s => f s a) fun s => hf1 s a ha
    choose! F hF1 hF2 using hF
    intro b hb
    let g : ℕ → Ordinal.{u} := fun n => Nat.rec (max b ρ) (fun _ c => max (F c) c + 1) n
    have hgs : ∀ n, g (n + 1) = max (F (g n)) (g n) + 1 := fun n => rfl
    have hg : ∀ n, g n < κ := by
      intro n
      induction n with
      | zero => exact max_lt hb hρ
      | succ n ih => rw [hgs]; exact hlim.add_one_lt (max_lt (hF1 _ ih) ih)
    have hlt : ∀ n, g n < g (n + 1) := fun n => by
      rw [hgs]; exact Order.lt_add_one_iff.2 (le_max_right _ _)
    have hle : ∀ n, g n < ⨆ n, g n := fun n => (hlt n).trans_le (Ordinal.le_iSup g (n + 1))
    have h0 : max b ρ < ⨆ n, g n := hle 0
    have hθ : ⨆ n, g n < κ := by
      obtain ⟨δ, hδ, h1⟩ := ctbl_sup hκ g hg
      exact (Ordinal.iSup_le h1).trans_lt hδ
    refine ⟨⨆ n, g n, ⟨hθ, (le_max_right _ _).trans_lt h0, fun a ha => ?_, fun s a ha => ?_⟩,
      (le_max_left _ _).trans_lt h0⟩
    · obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (f := g)).1 ha
      exact (Order.add_one_le_iff.2 hn).trans_lt (hle n)
    · obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (f := g)).1 ha
      refine ⟨f s (g n), ?_, fun x hx hy => hf2 s (g n) (hg n) x (fun i => ?_) hy⟩
      · refine lt_of_le_of_lt (hF2 _ (hg n) s) (lt_trans ?_ (hle (n + 1)))
        rw [hgs]; exact Order.lt_add_one_iff.2 (le_max_left _ _)
      · exact vonNeumann_subset_of_le hn.le (hx i)
  · intro γ hγ h0 hl
    refine ⟨hγ, ?_, fun a ha => ?_, fun s a ha => ?_⟩
    · obtain ⟨x, hx, -, h1⟩ := hl 0 (pos_iff_ne_zero.2 h0)
      exact hx.2.1.trans h1
    · obtain ⟨x, hx, h2, h1⟩ := hl a ha
      exact (hx.2.2.1 a h2).trans h1
    · obtain ⟨x, hx, h2, h1⟩ := hl a ha
      obtain ⟨b, hb, h3⟩ := hx.2.2.2 s a h2
      exact ⟨b, hb.trans h1, h3⟩

variable {ρ θ : Ordinal.{u}}

/-- The inclusion of `V_ θ` in `V_ κ`. -/
def incl (h : θ < κ) : Dom (V_ θ) ↪[LSet] Dom (V_ κ) where
  toFun x := ⟨x.1, vonNeumann_subset_of_le h.le x.2⟩
  inj' x y hxy := Subtype.ext (congrArg (fun z : Dom (V_ κ) => z.1) hxy)
  map_fun' f := Empty.elim f
  map_rel' r x := by cases r; exact Iff.rfl

theorem fin_bound {n : ℕ} (hθ : ClosePt κ ρ θ) (x : Fin n → Dom (V_ θ)) :
    ∃ a < θ, ∀ i, (x i).1 ∈ V_ a := by
  have h0 : 0 < θ := lt_of_le_of_lt zero_le hθ.2.1
  refine ⟨Finset.univ.sup fun i => rank (x i).1 + 1, ?_, fun i => ?_⟩
  · exact (Finset.sup_lt_iff h0).2 fun i _ => hθ.2.2.1 _ (dom_rank (x i))
  · rw [mem_vonNeumann]
    exact (Order.lt_add_one_iff.2 le_rfl).trans_le
      (Finset.le_sup (f := fun i => rank (x i).1 + 1) (Finset.mem_univ i))

theorem incl_elem (hθ : ClosePt κ ρ θ) {α : Type} (φ : LSet.Formula α) (v : α → Dom (V_ θ)) :
    φ.Realize (fun a => incl hθ.1 (v a)) ↔ φ.Realize v := by
  refine ((incl hθ.1).toElementaryEmbedding ?_).map_formula φ v
  intro n ψ x a ha
  obtain ⟨a0, ha0, hx⟩ := fin_bound hθ x
  let g : Empty ⊕ Fin (n + 1) → Option (Fin n) :=
    Sum.elim (fun e => e.elim) (Fin.lastCases none some)
  have key : ∀ y : Dom (V_ κ), (ψ.toFormula.relabel g).Realize
      (fun o => o.elim y (incl hθ.1 ∘ x)) ↔
      ψ.Realize default (Fin.snoc (incl hθ.1 ∘ x) y : Fin (n + 1) → Dom (V_ κ)) := by
    intro y
    rw [FirstOrder.Language.Formula.realize_relabel, FirstOrder.Language.BoundedFormula.realize_toFormula]
    have e1 : ((fun o : Option (Fin n) => o.elim y (incl hθ.1 ∘ x)) ∘ g) ∘ Sum.inl =
        (default : Empty → Dom (V_ κ)) := Subsingleton.elim _ _
    have e2 : ((fun o : Option (Fin n) => o.elim y (incl hθ.1 ∘ x)) ∘ g) ∘ Sum.inr =
        (Fin.snoc (incl hθ.1 ∘ x) y : Fin (n + 1) → Dom (V_ κ)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [g]
      · simp [g]
    rw [e1, e2]
  obtain ⟨b, hb, h1⟩ := hθ.2.2.2 ⟨n, ψ.toFormula.relabel g⟩ a0 ha0
  obtain ⟨y, hy, h2⟩ := h1 (incl hθ.1 ∘ x) hx ⟨a, (key a).2 ha⟩
  exact ⟨⟨y.1, vonNeumann_subset_of_le hb.le hy⟩, (key y).1 h2⟩

theorem close_worldly (w : Dom (V_ κ))
    (hw1 : ∃ e : Dom (V_ κ), e.1 ∈ w.1 ∧ ∀ t : Dom (V_ κ), t.1 ∉ e.1)
    (hw2 : ∀ x : Dom (V_ κ), x.1 ∈ w.1 → ∃ s : Dom (V_ κ), s.1 ∈ w.1 ∧
      ∀ t : Dom (V_ κ), t.1 ∈ s.1 ↔ t.1 ∈ x.1 ∨ t = x)
    (hθ : ClosePt κ (rank w.1) θ) : Worldly θ := by
  classical
  have hs := hθ.2.2.1
  have tr : ∀ {x y : ZFSet.{u}}, x ∈ V_ θ → y ∈ x → y ∈ V_ θ := fun hx hy => dom_mem hx hy
  have hsub : ∀ {x y : ZFSet.{u}}, y ∈ V_ θ → x ⊆ y → x ∈ V_ θ :=
    fun hy hxy => mem_vonNeumann_of_subset hxy hy
  constructor
  · intro x y h
    apply Subtype.ext
    ext z
    exact ⟨fun hz => (h ⟨z, tr x.2 hz⟩).1 hz, fun hz => (h ⟨z, tr y.2 hz⟩).2 hz⟩
  · rintro x ⟨y, hy⟩
    obtain ⟨z, hz, hxz⟩ := ZFSet.regularity x.1 (fun h => by
      rw [h] at hy; exact ZFSet.notMem_empty _ hy)
    refine ⟨⟨z, tr x.2 hz⟩, hz, fun t ht htx => ?_⟩
    have : t.1 ∈ x.1 ∩ z := ZFSet.mem_inter.2 ⟨htx, ht⟩
    rw [hxz] at this
    exact ZFSet.notMem_empty _ this
  · intro x y
    refine ⟨⟨{x.1, y.1}, ?_⟩, fun t => ?_⟩
    · rw [mem_vonNeumann, ZFSet.rank_pair]
      exact max_lt (hs _ (dom_rank x)) (hs _ (dom_rank y))
    · simp only [ZFSet.mem_pair, Subtype.ext_iff]
  · intro x
    refine ⟨⟨⋃₀ x.1, ?_⟩, fun t => ?_⟩
    · exact mem_vonNeumann.2 ((rank_sUnion_le _).trans_lt (dom_rank x))
    · rw [ZFSet.mem_sUnion]
      exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, tr x.2 hz⟩, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z.1, hz, h⟩⟩
  · intro x
    refine ⟨⟨ZFSet.powerset x.1, ?_⟩, fun t => ?_⟩
    · rw [mem_vonNeumann, ZFSet.rank_powerset]
      exact hs _ (dom_rank x)
    · rw [ZFSet.mem_powerset]
      exact (sub_iff t.2).symm
  · have hwθ : w.1 ∈ V_ θ := mem_vonNeumann.2 hθ.2.1
    refine ⟨⟨w.1, hwθ⟩, ?_, fun x hx => ?_⟩
    · obtain ⟨e, he, h⟩ := hw1
      exact ⟨⟨e.1, tr hwθ he⟩, he, fun t => h (incl hθ.1 t)⟩
    · obtain ⟨s, hs, h⟩ := hw2 (incl hθ.1 x) hx
      refine ⟨⟨s.1, tr hwθ hs⟩, hs, fun t => (h (incl hθ.1 t)).trans (or_congr Iff.rfl ?_)⟩
      exact (incl hθ.1).injective.eq_iff
  · intro n φ p a
    refine ⟨⟨ZFSet.sep (fun z => ∃ h : z ∈ V_ θ, φ.Realize (fun o => o.elim ⟨z, h⟩ p)) a.1,
      hsub a.2 ZFSet.sep_subset⟩, fun x => ?_⟩
    rw [ZFSet.mem_sep]
    exact and_congr_right' ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
  · intro n φ p a hf
    let g : Option (Option (Fin n)) → Option (Fin (n + 1)) :=
      Option.map (fun o => o.elim 0 Fin.succ)
    have key : ∀ x y : Dom (V_ θ), (φ.relabel g).Realize
        (fun o => o.elim y (Fin.cons x p : Fin (n + 1) → Dom (V_ θ))) ↔
        φ.Realize (fun o => o.elim y fun o' => o'.elim x p) := by
      intro x y
      rw [FirstOrder.Language.Formula.realize_relabel]
      have : (fun o : Option (Fin (n + 1)) =>
          o.elim y (Fin.cons x p : Fin (n + 1) → Dom (V_ θ))) ∘ g =
          fun o => o.elim y fun o' => o'.elim x p := by
        funext o
        rcases o with _ | _ | o <;> simp [g]
      rw [this]
    have hinc : ∀ (y : Dom (V_ θ)) (q : Fin (n + 1) → Dom (V_ θ)),
        (fun o : Option (Fin (n + 1)) => incl hθ.1 (o.elim y q)) =
          fun o => o.elim (incl hθ.1 y) (incl hθ.1 ∘ q) := by
      intro y q
      funext o
      cases o <;> rfl
    obtain ⟨a0, ha0, hp⟩ := fin_bound hθ (Fin.cons a p : Fin (n + 1) → Dom (V_ θ))
    obtain ⟨b, hb, h1⟩ := hθ.2.2.2 ⟨n + 1, φ.relabel g⟩ a0 ha0
    refine ⟨⟨ZFSet.sep (fun y => ∃ h : y ∈ V_ θ, ∃ x : Dom (V_ θ), x.1 ∈ a.1 ∧
      φ.Realize (fun o => o.elim ⟨y, h⟩ fun o' => o'.elim x p)) (V_ b),
      hsub (vonNeumann_mem_of_lt hb) ZFSet.sep_subset⟩, fun y => ?_⟩
    rw [ZFSet.mem_sep]
    refine ⟨fun ⟨_, _, h⟩ => h, fun ⟨x, hx, h⟩ => ⟨?_, y.2, x, hx, h⟩⟩
    have hy : (φ.relabel g).Realize (fun o => o.elim (incl hθ.1 y)
        (incl hθ.1 ∘ (Fin.cons x p : Fin (n + 1) → Dom (V_ θ)))) := by
      rw [← hinc, incl_elem hθ, key]
      exact h
    obtain ⟨y', hy', h2⟩ := h1 (incl hθ.1 ∘ (Fin.cons x p : Fin (n + 1) → Dom (V_ θ)))
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact dom_mem (hp 0) hx
        · exact hp j.succ) ⟨_, hy⟩
    let y'' : Dom (V_ θ) := ⟨y'.1, vonNeumann_subset_of_le hb.le hy'⟩
    have h3 : φ.Realize (fun o => o.elim y'' fun o' => o'.elim x p) := by
      rw [← key, ← incl_elem hθ, hinc]
      exact h2
    rw [hf x y y'' h h3]
    exact hy'
  · intro x hne hdis
    choose! c hc using hne
    let C : ZFSet.{u} := ZFSet.sep (fun z => ∃ y : Dom (V_ θ), y.1 ∈ x.1 ∧ z = (c y).1) (⋃₀ x.1)
    have hC : ∀ z, z ∈ C ↔ z ∈ ⋃₀ x.1 ∧ ∃ y : Dom (V_ θ), y.1 ∈ x.1 ∧ z = (c y).1 :=
      fun z => ZFSet.mem_sep
    have hCθ : C ∈ V_ θ := mem_vonNeumann.2
      (((rank_mono ZFSet.sep_subset).trans (rank_sUnion_le _)).trans_lt (dom_rank x))
    refine ⟨⟨C, hCθ⟩, fun y hy => ⟨c y, hc y hy, ?_, fun z' hz' hz'c => ?_⟩⟩
    · exact (hC _).2 ⟨ZFSet.mem_sUnion.2 ⟨y.1, hy, hc y hy⟩, y, hy, rfl⟩
    · obtain ⟨-, y', hy', h⟩ := (hC _).1 hz'c
      have h1 : z' = c y' := Subtype.ext h
      rw [h1, hdis y y' z' hy hy' hz' (h1 ▸ hc y' hy')]

theorem club_worldly (h : Worldly κ) (hκ : ℵ₀ < κ.cof) :
    ∃ C, ClubIn C κ ∧ ∀ θ ∈ C, Worldly θ := by
  obtain ⟨w, hw1, hw2⟩ := h.infinity
  exact ⟨_, close_club h hκ _ (dom_rank w), fun θ hθ => close_worldly w hw1 hw2 hθ⟩

theorem cof_omega (h : Worldly κ) (hn : ∀ θ < κ, ¬ Worldly θ) : κ.cof = ℵ₀ := by
  have hlim := worldly_limit h
  refine le_antisymm (not_lt.1 fun hκ => ?_) ?_
  · obtain ⟨C, hC, hCw⟩ := club_worldly h hκ
    obtain ⟨θ, hθ, -⟩ := hC.2.1 0 (pos_iff_ne_zero.2 hlim.ne_bot)
    exact hn θ (hC.1 hθ) (hCw θ hθ)
  · exact Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 hlim)

end Club

section Card
variable {θ : Ordinal.{u}}

/-- `p` is the ordered pair of `x` and `y`, expressed inside `U`. -/
def Pr (U : ZFSet.{u}) (p x y : Dom U) : Prop :=
  ∀ z : Dom U, z.1 ∈ p.1 ↔
    (∀ w : Dom U, w.1 ∈ z.1 ↔ w = x) ∨ ∀ w : Dom U, w.1 ∈ z.1 ↔ w = x ∨ w = y

theorem Dfn.pr {U : ZFSet.{u}} {α : Type} (i j k : α) :
    Dfn U (fun w : α → Dom U => Pr U (w i) (w j) (w k)) := by
  unfold Pr
  exact Dfn.all (Dfn.iff (Dfn.mem _ _) (Dfn.or (Dfn.all (Dfn.iff (Dfn.mem _ _) (Dfn.eq _ _)))
    (Dfn.all (Dfn.iff (Dfn.mem _ _) (Dfn.or (Dfn.eq _ _) (Dfn.eq _ _))))))

theorem pair_dom (hθ : Order.IsSuccLimit θ) (x y : Dom (V_ θ)) : ZFSet.pair x.1 y.1 ∈ V_ θ := by
  have h1 := hθ.add_one_lt (dom_rank x)
  have h2 := hθ.add_one_lt (dom_rank y)
  rw [ZFSet.pair, mem_vonNeumann, ZFSet.rank_pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  exact max_lt (hθ.add_one_lt h1) (hθ.add_one_lt (max_lt h1 h2))

theorem pr_iff (hθ : Order.IsSuccLimit θ) (p x y : Dom (V_ θ)) :
    Pr _ p x y ↔ p.1 = ZFSet.pair x.1 y.1 := by
  have e1 : ∀ z : Dom (V_ θ), (∀ w : Dom (V_ θ), w.1 ∈ z.1 ↔ w = x) ↔ z.1 = {x.1} := by
    intro z
    constructor
    · intro h
      ext w
      rw [ZFSet.mem_singleton]
      exact ⟨fun hw => congrArg Subtype.val ((h ⟨w, dom_mem z.2 hw⟩).1 hw),
        fun hw => hw ▸ (h x).2 rfl⟩
    · intro h w
      rw [h, ZFSet.mem_singleton, Subtype.ext_iff]
  have e2 : ∀ z : Dom (V_ θ), (∀ w : Dom (V_ θ), w.1 ∈ z.1 ↔ w = x ∨ w = y) ↔
      z.1 = {x.1, y.1} := by
    intro z
    constructor
    · intro h
      ext w
      rw [ZFSet.mem_pair]
      constructor
      · intro hw
        exact ((h ⟨w, dom_mem z.2 hw⟩).1 hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (hw | hw)
        · exact hw ▸ (h x).2 (Or.inl rfl)
        · exact hw ▸ (h y).2 (Or.inr rfl)
    · intro h w
      rw [h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
  unfold Pr
  simp only [e1, e2]
  constructor
  · intro h
    ext z
    rw [ZFSet.pair, ZFSet.mem_pair]
    constructor
    · intro hz
      exact (h ⟨z, dom_mem p.2 hz⟩).1 hz
    · intro hz
      have hz' : z ∈ V_ θ := dom_mem (pair_dom hθ x y) (by rw [ZFSet.pair, ZFSet.mem_pair]; exact hz)
      exact (h ⟨z, hz'⟩).2 hz
  · intro h z
    rw [h, ZFSet.pair, ZFSet.mem_pair]

/-- `f` is a partial collapsing map for the relation `R`. -/
def Att (U : ZFSet.{u}) (f R : Dom U) : Prop :=
  ∀ p : Dom U, p.1 ∈ f.1 → ∀ v y : Dom U, Pr U p v y →
    (∀ z : Dom U, z.1 ∈ y.1 ↔ ∃ v' r q : Dom U, r.1 ∈ R.1 ∧ Pr U r v' v ∧ q.1 ∈ f.1 ∧ Pr U q v' z) ∧
    ∀ v' r : Dom U, r.1 ∈ R.1 → Pr U r v' v → ∃ q z : Dom U, q.1 ∈ f.1 ∧ Pr U q v' z

theorem Dfn.att {U : ZFSet.{u}} {α : Type} (i j : α) :
    Dfn U (fun w : α → Dom U => Att U (w i) (w j)) := by
  unfold Att
  exact Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.all (Dfn.all (Dfn.imp (Dfn.pr _ _ _) (Dfn.and
    (Dfn.all (Dfn.iff (Dfn.mem _ _) (Dfn.ex (Dfn.ex (Dfn.ex (Dfn.and (Dfn.mem _ _)
      (Dfn.and (Dfn.pr _ _ _) (Dfn.and (Dfn.mem _ _) (Dfn.pr _ _ _)))))))))
    (Dfn.all (Dfn.all (Dfn.imp (Dfn.mem _ _) (Dfn.imp (Dfn.pr _ _ _)
      (Dfn.ex (Dfn.ex (Dfn.and (Dfn.mem _ _) (Dfn.pr _ _ _)))))))))))))

theorem worldly_card (h : Worldly θ) : θ.card.ord = θ := by
  classical
  by_contra hne
  have hlim := worldly_limit h
  have hα : θ.card.ord < θ := lt_of_le_of_ne (Cardinal.ord_card_le θ) hne
  obtain ⟨α, hαd⟩ : ∃ α, α = θ.card.ord := ⟨_, rfl⟩
  rw [← hαd] at hα
  obtain ⟨g, k, hg, hk, hgk⟩ : ∃ g k : Ordinal.{u} → Ordinal.{u}, (∀ v < α, g v < θ) ∧
      (∀ z < θ, k z < α) ∧ ∀ z < θ, g (k z) = z := by
    have h1 : #(Set.Iio α) = #(Set.Iio θ) := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, hαd, Cardinal.card_ord]
    obtain ⟨E⟩ := Cardinal.eq.1 h1
    refine ⟨fun v => if hv : v < α then (E ⟨v, hv⟩).1 else 0,
      fun z => if hz : z < θ then (E.symm ⟨z, hz⟩).1 else 0, fun v hv => ?_, fun z hz => ?_,
      fun z hz => ?_⟩
    · simp only [hv, dif_pos]; exact (E ⟨v, hv⟩).2
    · simp only [hz, dif_pos]; exact (E.symm ⟨z, hz⟩).2
    · have h2 : (E.symm ⟨z, hz⟩).1 < α := (E.symm ⟨z, hz⟩).2
      simp only [hz, dif_pos, h2, Subtype.coe_eta, Equiv.apply_symm_apply]
  let O : Ordinal.{u} → ZFSet.{u} := Ordinal.toZFSet
  have hOr : ∀ a, rank (O a) = a := fun a => Ordinal.rank_toZFSet a
  have hOi : ∀ a b, O a = O b → a = b := fun a b hab => by rw [← hOr a, hab, hOr]
  have hOm : ∀ x a, x ∈ O a ↔ ∃ b < a, O b = x := fun x a => Ordinal.mem_toZFSet_iff
  have hOθ : ∀ a < θ, O a ∈ V_ θ := fun a ha => mem_vonNeumann.2 (by rwa [hOr])
  have hpr : ∀ a b c, a < c → b < c → ZFSet.pair (O a) (O b) ∈ V_ (c + 1 + 1) := by
    intro a b c ha hb
    rw [ZFSet.pair, mem_vonNeumann, ZFSet.rank_pair, ZFSet.rank_pair, ZFSet.rank_singleton,
      hOr, hOr]
    have h1 : Order.succ a < c + 1 := (Order.succ_le_of_lt ha).trans_lt
      (Order.lt_add_one_iff.2 le_rfl)
    have h2 : Order.succ b < c + 1 := (Order.succ_le_of_lt hb).trans_lt
      (Order.lt_add_one_iff.2 le_rfl)
    have h3 : ∀ d : Ordinal.{u}, d < c + 1 → Order.succ d < c + 1 + 1 := fun d hd =>
      (Order.succ_le_of_lt hd).trans_lt (Order.lt_add_one_iff.2 le_rfl)
    exact max_lt (h3 _ h1) (h3 _ (max_lt h1 h2))
  have hVs : ∀ c < θ, V_ (c + 1 + 1) ∈ V_ θ := fun c hc =>
    vonNeumann_mem_of_lt (hlim.add_one_lt (hlim.add_one_lt hc))
  -- the relation on `α` that copies the order of `θ`
  let Rs : ZFSet.{u} := ZFSet.sep (fun p => ∃ v' < α, ∃ v < α, g v' < g v ∧
    p = ZFSet.pair (O v') (O v)) (V_ (α + 1 + 1))
  have hRs : Rs ∈ V_ θ := mem_vonNeumann_of_subset ZFSet.sep_subset (hVs α hα)
  have mR : ∀ p, p ∈ Rs ↔ ∃ v' < α, ∃ v < α, g v' < g v ∧ p = ZFSet.pair (O v') (O v) := by
    intro p
    refine ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨v', hv', v, hv, -, rfl⟩ := h
    exact hpr v' v α hv' hv
  let R : Dom (V_ θ) := ⟨Rs, hRs⟩
  let A : Dom (V_ θ) := ⟨O α, hOθ α hα⟩
  let D : Ordinal.{u} → Dom (V_ θ) := fun a => if ha : a < θ then ⟨O a, hOθ a ha⟩ else A
  have hD : ∀ a < θ, (D a).1 = O a := fun a ha => by simp only [D, ha, dif_pos]
  -- any partial collapsing map takes the value `g v` at `v`
  have huniq : ∀ f : Dom (V_ θ), Att _ f R → ∀ b, ∀ v < α, g v = b → ∀ y : Dom (V_ θ),
      ZFSet.pair (O v) y.1 ∈ f.1 → y.1 = O (g v) := by
    intro f hf b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    rintro v hv rfl y hy
    have hvθ := hv.trans hα
    obtain ⟨h1, h2⟩ := hf ⟨_, dom_mem f.2 hy⟩ hy (D v) y ((pr_iff hlim _ _ _).2 (by rw [hD v hvθ]))
    ext z
    rw [hOm]
    constructor
    · intro hz
      obtain ⟨v', r, q, hr, hr', hq, hq'⟩ := (h1 ⟨z, dom_mem y.2 hz⟩).1 hz
      rw [pr_iff hlim, hD v hvθ] at hr'
      rw [pr_iff hlim] at hq'
      obtain ⟨a', ha', a, ha, haa, hra⟩ := (mR _).1 hr
      rw [hr'] at hra
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 hra
      have e3 := hOi _ _ e2
      subst e3
      rw [hq', e1] at hq
      exact ⟨g a', haa, (ih (g a') haa a' ha' rfl ⟨z, dom_mem y.2 hz⟩ hq).symm⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have hζθ := hζ.trans (hg v hv)
      have hkζ := hk ζ hζθ
      have hkθ := hkζ.trans hα
      let r : Dom (V_ θ) := ⟨_, pair_dom hlim (D (k ζ)) (D v)⟩
      have hrR : r.1 ∈ R.1 := (mR _).2 ⟨k ζ, hkζ, v, hv, by rwa [hgk ζ hζθ], by
        show ZFSet.pair (D (k ζ)).1 (D v).1 = _
        rw [hD _ hkθ, hD _ hvθ]⟩
      have hrP : Pr _ r (D (k ζ)) (D v) := (pr_iff hlim _ _ _).2 rfl
      obtain ⟨q, z, hq, hq'⟩ := h2 (D (k ζ)) r hrR hrP
      have hz := hq
      rw [(pr_iff hlim _ _ _).1 hq', hD _ hkθ] at hz
      have h3 := ih (g (k ζ)) (by rwa [hgk ζ hζθ]) (k ζ) hkζ rfl z hz
      rw [hgk ζ hζθ] at h3
      rw [← h3]
      exact (h1 z).2 ⟨D (k ζ), r, q, hrR, hrP, hq, hq'⟩
  -- partial collapsing maps exist
  have hexi : ∀ v < α, ∃ f : Dom (V_ θ), Att _ f R ∧ ZFSet.pair (O v) (O (g v)) ∈ f.1 := by
    intro v hv
    have hc : max α (g v + 1) < θ := max_lt hα (hlim.add_one_lt (hg v hv))
    let F : ZFSet.{u} := ZFSet.sep (fun p => ∃ a < α, g a ≤ g v ∧
      p = ZFSet.pair (O a) (O (g a))) (V_ (max α (g v + 1) + 1 + 1))
    have hF : F ∈ V_ θ := mem_vonNeumann_of_subset ZFSet.sep_subset (hVs _ hc)
    have mF : ∀ p, p ∈ F ↔ ∃ a < α, g a ≤ g v ∧ p = ZFSet.pair (O a) (O (g a)) := by
      intro p
      refine ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨a, ha, hav, rfl⟩ := h
      exact hpr _ _ _ (ha.trans_le (le_max_left _ _))
        ((Order.lt_add_one_iff.2 hav).trans_le (le_max_right _ _))
    refine ⟨⟨F, hF⟩, ?_, (mF _).2 ⟨v, hv, le_rfl, rfl⟩⟩
    intro p hp x y hxy
    obtain ⟨a, ha, hav, hpa⟩ := (mF _).1 hp
    rw [pr_iff hlim, hpa] at hxy
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.1 hxy
    have step : ∀ a' < α, g a' < g a → ∃ q : Dom (V_ θ), q.1 ∈ F ∧ Pr _ q (D a') (D (g a')) := by
      intro a' ha' haa
      have h1 := pair_dom hlim (D a') (D (g a'))
      refine ⟨⟨_, h1⟩, (mF _).2 ⟨a', ha', haa.le.trans hav, ?_⟩, (pr_iff hlim _ _ _).2 rfl⟩
      show ZFSet.pair (D a').1 (D (g a')).1 = _
      rw [hD _ (ha'.trans hα), hD _ (hg a' ha')]
    constructor
    · intro z
      rw [← hy, hOm]
      constructor
      · rintro ⟨ζ, hζ, hz⟩
        have hζθ := hζ.trans (hg a ha)
        have hkζ := hk ζ hζθ
        obtain ⟨q, hq, hq'⟩ := step (k ζ) hkζ (by rwa [hgk ζ hζθ])
        have hzD : z = D (g (k ζ)) := Subtype.ext (by rw [hgk ζ hζθ, hD ζ hζθ, hz])
        refine ⟨D (k ζ), ⟨_, pair_dom hlim (D (k ζ)) x⟩, q, ?_, (pr_iff hlim _ _ _).2 rfl, hq,
          hzD ▸ hq'⟩
        refine (mR _).2 ⟨k ζ, hkζ, a, ha, by rwa [hgk ζ hζθ], ?_⟩
        show ZFSet.pair (D (k ζ)).1 x.1 = _
        rw [hD _ (hkζ.trans hα), hx]
      · rintro ⟨x', r, q, hr, hr', hq, hq'⟩
        obtain ⟨b', hb', b, hb, hbb, hrb⟩ := (mR _).1 hr
        rw [pr_iff hlim, hrb] at hr'
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 hr'
        have e3 : b = a := hOi _ _ (e2.trans hx.symm)
        obtain ⟨c, hc, -, hqc⟩ := (mF _).1 hq
        rw [pr_iff hlim, hqc] at hq'
        obtain ⟨e4, e5⟩ := ZFSet.pair_inj.1 hq'
        have e6 : c = b' := hOi _ _ (e4.trans e1.symm)
        subst e3 e6
        exact ⟨g c, hbb, e5⟩
    · intro x' r hr hr'
      obtain ⟨b', hb', b, hb, hbb, hrb⟩ := (mR _).1 hr
      rw [pr_iff hlim, hrb] at hr'
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 hr'
      have e3 : b = a := hOi _ _ (e2.trans hx.symm)
      subst e3
      obtain ⟨q, hq, hq'⟩ := step b' hb' hbb
      have hxD : x' = D b' := Subtype.ext (by rw [hD _ (hb'.trans hα), e1])
      exact ⟨q, D (g b'), hq, hxD ▸ hq'⟩
  -- replacement collects all ordinals below `θ`
  let S : Dom (V_ θ) → Dom (V_ θ) → (Option Unit → Dom (V_ θ)) → Prop := fun x y w =>
    x.1 ∈ (w none).1 ∧ ∃ f : Dom (V_ θ), Att _ f (w (some ())) ∧
      ∃ p : Dom (V_ θ), p.1 ∈ f.1 ∧ Pr _ p x y
  have hS : Dfn (V_ θ) (fun w : Option (Option (Option Unit)) → Dom (V_ θ) =>
      S (w (some none)) (w none) (fun a => w (some (some a)))) :=
    Dfn.and (Dfn.mem _ _) (Dfn.ex (Dfn.and (Dfn.att _ _) (Dfn.ex (Dfn.and (Dfn.mem _ _)
      (Dfn.pr _ _ _)))))
  have hval : ∀ x y, S x y (fun o => o.elim A fun _ => R) → ∃ v < α, x.1 = O v ∧ y.1 = O (g v) := by
    rintro x y ⟨hx, f, hf, p, hp, hpxy⟩
    obtain ⟨v, hv, hvx⟩ := (hOm _ _).1 hx
    rw [(pr_iff hlim _ _ _).1 hpxy, ← hvx] at hp
    exact ⟨v, hv, hvx.symm, huniq f hf _ v hv rfl y hp⟩
  obtain ⟨b, hb⟩ := repl h S hS (fun o => o.elim A fun _ => R) A (fun x y y' h1 h2 => by
    obtain ⟨v, -, e1, e2⟩ := hval x y h1
    obtain ⟨v', -, e3, e4⟩ := hval x y' h2
    have := hOi _ _ (e1.symm.trans e3)
    subst this
    exact Subtype.ext (e2.trans e4.symm))
  have hbθ := dom_rank b
  have hkb := hk _ hbθ
  obtain ⟨f, hf, hpf⟩ := hexi (k (rank b.1)) hkb
  rw [hgk _ hbθ] at hpf
  have hxA : (D (k (rank b.1))).1 ∈ A.1 := by
    rw [hD _ (hkb.trans hα)]
    exact (hOm _ _).2 ⟨_, hkb, rfl⟩
  have hmem : (D (rank b.1)).1 ∈ b.1 := by
    refine (hb _).2 ⟨D (k (rank b.1)), hxA, hxA, f, hf, ⟨_, dom_mem f.2 hpf⟩, hpf, ?_⟩
    rw [pr_iff hlim, hD _ (hkb.trans hα), hD _ hbθ]
  have := rank_lt_of_mem hmem
  rw [hD _ hbθ, hOr] at this
  exact lt_irrefl _ this

end Card

end WorldlyProof

theorem OMA.solution : type_of% @OMA.S_mo_263275.main :=
  ⟨fun _ h => WorldlyProof.worldly_card h, fun _ h hκ => WorldlyProof.club_worldly h hκ, fun _ h hn => WorldlyProof.cof_omega h hn⟩
