import OMAStatements.S_mo_268813

open OMA.S_mo_268813 FirstOrder ZFSet

namespace P268813

variable {α β l : Ordinal.{0}}

theorem mem_trans {x y : ZFSet.{0}} (hx : x ∈ y) (hy : y ∈ vonNeumann α) : x ∈ vonNeumann α :=
  (isTransitive_vonNeumann α).mem_trans hx hy

theorem map_mem (k : Lev α ↪ₑ[Language.graph] Lev β) (a b : Lev α) :
    (k a).1 ∈ (k b).1 ↔ a.1 ∈ b.1 := by
  have h := k.map_rel Language.adj ![a, b]
  have h1 : Language.Structure.RelMap (Language.adj : Language.graph.Relations 2) ![a, b] ↔ a.1 ∈ b.1 :=
    Iff.rfl
  have h2 : Language.Structure.RelMap (Language.adj : Language.graph.Relations 2) (k ∘ ![a, b]) ↔
      (k a).1 ∈ (k b).1 := Iff.rfl
  exact h2.symm.trans (h.trans h1)

open Language in
/-- z = {a, b} -/
def upF : Language.graph.Formula (Fin 3) :=
  ∀' ((adj.boundedFormula₂ (&0) (Term.var (Sum.inl 0))) ⇔
    ((&0 =' Term.var (Sum.inl 1)) ⊔ (&0 =' Term.var (Sum.inl 2))))

open Language in
/-- B has at most one member that contains s -/
def oneF : Language.graph.Formula (Fin 2) :=
  ∀' ∀' ((adj.boundedFormula₂ (&0) (Term.var (Sum.inl 0))) ⟹
    ((adj.boundedFormula₂ (&1) (Term.var (Sum.inl 0))) ⟹
    ((adj.boundedFormula₂ (Term.var (Sum.inl 1)) (&0)) ⟹
    ((adj.boundedFormula₂ (Term.var (Sum.inl 1)) (&1)) ⟹ (&0 =' &1)))))

open Language in
/-- z is transitive -/
def trF : Language.graph.Formula (Fin 1) :=
  ∀' ∀' ((adj.boundedFormula₂ (&0) (Term.var (Sum.inl 0))) ⟹
    ((adj.boundedFormula₂ (&1) (&0)) ⟹ (adj.boundedFormula₂ (&1) (Term.var (Sum.inl 0)))))

open Language in
/-- z is contained in w -/
def subF : Language.graph.Formula (Fin 2) :=
  ∀' ((adj.boundedFormula₂ (&0) (Term.var (Sum.inl 0))) ⟹
    (adj.boundedFormula₂ (&0) (Term.var (Sum.inl 1))))

theorem relMap (α : Ordinal.{0}) (a b : Lev α) :
    Language.Structure.RelMap (Language.adj : Language.graph.Relations 2) ![a, b] ↔ a.1 ∈ b.1 := Iff.rfl

theorem realize_up (z a b : Lev α) : upF.Realize ![z, a, b] ↔ z.1 = {a.1, b.1} := by
  have h : upF.Realize ![z, a, b] ↔ ∀ w : Lev α, w.1 ∈ z.1 ↔ (w = a ∨ w = b) := by
    simp [upF, Language.Formula.Realize, Language.BoundedFormula.realize_rel₂, relMap, Fin.snoc]
  rw [h]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw
      rcases (h ⟨w, mem_trans hw z.2⟩).1 hw with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (rfl | rfl)
      · exact (h a).2 (Or.inl rfl)
      · exact (h b).2 (Or.inr rfl)
  · intro h w
    rw [h, ZFSet.mem_pair]
    exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg _) (congrArg _)⟩

theorem realize_one (B s : Lev α) : oneF.Realize ![B, s] ↔
    ∀ p q : Lev α, p.1 ∈ B.1 → q.1 ∈ B.1 → s.1 ∈ p.1 → s.1 ∈ q.1 → p = q := by
  simp [oneF, Language.Formula.Realize, Language.BoundedFormula.realize_rel₂, relMap, Fin.snoc]

theorem realize_tr (z : Lev α) : trF.Realize ![z] ↔
    ∀ p q : Lev α, p.1 ∈ z.1 → q.1 ∈ p.1 → q.1 ∈ z.1 := by
  simp [trF, Language.Formula.Realize, Language.BoundedFormula.realize_rel₂, relMap, Fin.snoc]

theorem realize_sub (z w : Lev α) : subF.Realize ![z, w] ↔
    ∀ p : Lev α, p.1 ∈ z.1 → p.1 ∈ w.1 := by
  simp [subF, Language.Formula.Realize, Language.BoundedFormula.realize_rel₂, relMap, Fin.snoc]

theorem comp3 {M N : Type 1} (k : M → N) (a b c : M) : k ∘ ![a, b, c] = ![k a, k b, k c] := by
  funext i; fin_cases i <;> rfl

theorem comp2 {M N : Type 1} (k : M → N) (a b : M) : k ∘ ![a, b] = ![k a, k b] := by
  funext i; fin_cases i <;> rfl

theorem comp1 {M N : Type 1} (k : M → N) (a : M) : k ∘ ![a] = ![k a] := by
  funext i; fin_cases i; rfl

theorem map_up (k : Lev α ↪ₑ[Language.graph] Lev β) (z a b : Lev α) (h : z.1 = {a.1, b.1}) :
    (k z).1 = {(k a).1, (k b).1} := by
  have h1 := (k.map_formula upF ![z, a, b]).2 ((realize_up z a b).2 h)
  rw [comp3] at h1
  exact (realize_up _ _ _).1 h1

theorem map_pair (k : Lev α ↪ₑ[Language.graph] Lev β) (z a b : Lev α) (h : z.1 = pair a.1 b.1) :
    (k z).1 = pair (k a).1 (k b).1 := by
  have hs : ({a.1} : ZFSet) ∈ z.1 := by rw [h, pair, ZFSet.mem_pair]; exact Or.inl rfl
  have ht : ({a.1, b.1} : ZFSet) ∈ z.1 := by rw [h, pair, ZFSet.mem_pair]; exact Or.inr rfl
  let s : Lev α := ⟨{a.1}, mem_trans hs z.2⟩
  let t : Lev α := ⟨{a.1, b.1}, mem_trans ht z.2⟩
  have h1 := map_up k s a a (by ext w; simp [s])
  have h2 := map_up k t a b rfl
  have h3 := map_up k z s t h
  rw [h3, h1, h2, pair]
  congr 1
  ext w; simp

/-- the embedding fixes the points of V_κ -/
theorem fix (k : Lev α ↪ₑ[Language.graph] Lev β) (hl : l < α) {f : ZFSet.{0}} (hk : IsCut l k f)
    (hf : IsFunc (vonNeumann (l + 1)) (vonNeumann (l + 1)) f) {κ : Ordinal.{0}} (hκ : κ < l)
    (hc : IsCrit f κ) (x : Lev α) (hx : x.1 ∈ vonNeumann κ) : (k x).1 = x.1 := by
  have hκl : vonNeumann κ ⊆ vonNeumann l := vonNeumann_subset_of_le hκ.le
  have cut : ∀ y : Lev α, y.1 ∈ vonNeumann κ → (k y).1 ∩ vonNeumann l = y.1 := by
    intro y hy
    have hyl : y.1 ⊆ vonNeumann l := fun w hw => hκl (mem_trans hw hy)
    have h1 := hk y hyl
    have h2 := hc.1 y.1 hy
    have h3 : y.1 ∈ vonNeumann (l + 1) := by
      rw [vonNeumann_add_one, ZFSet.mem_powerset]; exact hyl
    exact (hf.2 y.1 h3).unique h1 h2
  let ξ := rank x.1
  have hξ : ξ < κ := mem_vonNeumann.1 hx
  have hVκ : vonNeumann ξ ∈ vonNeumann κ := vonNeumann_mem_of_lt hξ
  let V : Lev α := ⟨vonNeumann ξ, vonNeumann_mem_of_lt (hξ.trans (hκ.trans hl))⟩
  have hcV := cut V hVκ
  have htr : ∀ p ∈ (k V).1, ∀ q ∈ p, q ∈ (k V).1 := by
    have h1 := (k.map_formula trF ![V]).2 ((realize_tr V).2 fun p q hp hq => mem_trans hq hp)
    rw [comp1] at h1
    have h2 := (realize_tr _).1 h1
    intro p hp q hq
    have hp' := mem_trans hp (k V).2
    exact h2 ⟨p, hp'⟩ ⟨q, mem_trans hq hp'⟩ hp hq
  have hsub : ∀ w : ZFSet.{0}, w ∈ (k V).1 → w ∈ vonNeumann l := by
    intro w
    induction w using ZFSet.inductionOn with
    | _ w ih =>
      intro hw
      have h1 : w ⊆ vonNeumann ξ := by
        intro q hq
        have h2 := htr w hw q hq
        have h3 : q ∈ (k V).1 ∩ vonNeumann l := ZFSet.mem_inter.2 ⟨h2, ih q hq h2⟩
        rwa [hcV] at h3
      have h4 : w ∈ vonNeumann (ξ + 1) := by
        rw [vonNeumann_add_one, ZFSet.mem_powerset]; exact h1
      exact vonNeumann_subset_of_le (by
        have : ξ + 1 ≤ κ := Order.add_one_le_of_lt hξ
        exact this.trans hκ.le) h4
  have hxV : ∀ p ∈ (k x).1, p ∈ (k V).1 := by
    have h1 := (k.map_formula subF ![x, V]).2 ((realize_sub x V).2 fun p hp =>
      subset_vonNeumann_self x.1 hp)
    rw [comp2] at h1
    have h2 := (realize_sub _ _).1 h1
    intro p hp
    exact h2 ⟨p, mem_trans hp (k x).2⟩ hp
  have h5 := cut x hx
  ext p
  constructor
  · intro hp
    rw [← h5]
    exact ZFSet.mem_inter.2 ⟨hp, hsub p (hxV p hp)⟩
  · intro hp
    rw [← h5] at hp
    exact (ZFSet.mem_inter.1 hp).1

theorem common {n : ℕ} {f : Fin n → ZFSet.{0}} {κ : Fin n → Ordinal.{0}} (h1 : PhiOne n f κ l)
    (h2 : PhiTwo n f l) {i j : Fin n} (hij : i < j) :
    ∃ (α β : Ordinal.{0}) (k : Lev α ↪ₑ[Language.graph] Lev β), l < α ∧ l + 1 < α ∧
      IsCut l k (f j) ∧ ∀ A ⊆ vonNeumann (κ i), ∀ B, pair A B ∈ f i →
        ∃ b : Lev α, b.1 = B ∧ B ⊆ vonNeumann l ∧ (k b).1 ∩ vonNeumann l = B := by
  let α := max (l + 2) (rank (f i) + 1)
  have hα1 : l + 2 ≤ α := le_max_left _ _
  have hlt : l + 1 < l + 2 := by
    have : l + 2 = Order.succ (l + 1) := by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num
    rw [this]; exact Order.lt_succ _
  have hα2 : l + 1 < α := hlt.trans_le hα1
  have hα3 : l < α := (Order.lt_add_one_iff.2 le_rfl).trans hα2
  have hfα : f i ∈ vonNeumann α := by
    rw [mem_vonNeumann]
    exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_right _ _)
  obtain ⟨β, k, hk⟩ := (h1.ext j).2 α hα3
  refine ⟨α, β, k, hα3, hα2, hk, fun A hA B hAB => ?_⟩
  have hfi := (h1.ext i).1
  have hprod := ZFSet.pair_mem_prod.1 (hfi.1 hAB)
  have hBl : B ⊆ vonNeumann l := by
    have := hprod.2
    rwa [vonNeumann_add_one, ZFSet.mem_powerset] at this
  have hAl : A ⊆ vonNeumann l := hA.trans (vonNeumann_subset_of_le (h1.lt i).le)
  let F : Lev α := ⟨f i, hfα⟩
  let a : Lev α := ⟨A, vonNeumann_subset_of_le hα2.le hprod.1⟩
  let b : Lev α := ⟨B, vonNeumann_subset_of_le hα2.le hprod.2⟩
  let z : Lev α := ⟨pair A B, mem_trans hAB hfα⟩
  refine ⟨b, rfl, hBl, ?_⟩
  have h3 : (k z).1 ∈ (k F).1 := (map_mem k z F).2 hAB
  rw [map_pair k z a b rfl] at h3
  have hAκ : A ∈ vonNeumann (κ j) := by
    rw [mem_vonNeumann]
    exact lt_of_le_of_lt (subset_vonNeumann.1 hA) (h1.mono hij)
  rw [fix k hα3 hk (h1.ext j).1 (h1.lt j) (h1.crit j) a hAκ] at h3
  have h4 := h2 i j hij α β k hα3 hk F rfl A hAl _ h3
  exact (hfi.2 A hprod.1).unique h4 hAB

end P268813

theorem OMA.solution : type_of% @OMA.S_mo_268813.main := by
  intro n f κ l h1
  refine ⟨fun h2 i j hij A hA B hAB => ?_, fun i j hij hant h2 => ?_, fun hn i j hij => ?_⟩
  · obtain ⟨α, β, k, hl, -, hk, h⟩ := P268813.common h1 h2 hij
    obtain ⟨b, hb, hBl, hkb⟩ := h A hA B hAB
    have h3 := hk b (hb ▸ hBl)
    rwa [hkb, hb] at h3
  · obtain ⟨α, β, k, hl, -, hk, h⟩ := P268813.common h1 h2 hij
    obtain ⟨ℓ, hℓ, B, hB, hp⟩ := hant
    obtain ⟨b, rfl, hBl, hkb⟩ := h ℓ hℓ B hB
    set c := (κ i).toZFSet with hc
    set y := (κ j).toZFSet with hy
    obtain ⟨hzB, hsz⟩ := (hp (pair c y)).2 rfl
    let z : Lev α := ⟨pair c y, P268813.mem_trans hzB b.2⟩
    let s : Lev α := ⟨{c}, P268813.mem_trans hsz z.2⟩
    have hc' : c ∈ s.1 := ZFSet.mem_singleton.2 rfl
    let c' : Lev α := ⟨c, P268813.mem_trans hc' s.2⟩
    have hyt : y ∈ ({c, y} : ZFSet) := by simp
    have htz : ({c, y} : ZFSet) ∈ z.1 := by
      show _ ∈ pair c y
      rw [pair, ZFSet.mem_pair]; exact Or.inr rfl
    let y' : Lev α := ⟨y, P268813.mem_trans hyt (P268813.mem_trans htz z.2)⟩
    have hcκ : c ∈ vonNeumann (κ j) := by
      rw [mem_vonNeumann, Ordinal.rank_toZFSet]; exact h1.mono hij
    have hkc : (k c').1 = c :=
      P268813.fix k hl hk (h1.ext j).1 (h1.lt j) (h1.crit j) c' hcκ
    have hks : (k s).1 = {c} := by
      rw [P268813.map_up k s c' c' (by ext w; simp [s, c']), hkc]
      ext w; simp
    have hkz : (k z).1 = pair c (k y').1 := by rw [P268813.map_pair k z c' y' rfl, hkc]
    -- the image of B has at most one pair with first coordinate c
    have hone := (k.map_formula P268813.oneF ![b, s]).2 ((P268813.realize_one b s).2 (by
      intro p q hpB hqB hps hqs
      exact Subtype.ext (((hp p.1).1 ⟨hpB, hps⟩).trans ((hp q.1).1 ⟨hqB, hqs⟩).symm)))
    rw [P268813.comp2] at hone
    have hone' := (P268813.realize_one _ _).1 hone
    have hzkb : pair c y ∈ (k b).1 := by
      have : pair c y ∈ (k b).1 ∩ vonNeumann l := by rw [hkb]; exact hzB
      exact (ZFSet.mem_inter.1 this).1
    let w : Lev β := ⟨pair c y, P268813.mem_trans hzkb (k b).2⟩
    have hwz : w = k z := by
      refine hone' w (k z) hzkb ((P268813.map_mem k z b).2 hzB) ?_ ((P268813.map_mem k s z).2 hsz)
      rw [hks]; exact hsz
    have hky : (k y').1 = y := by
      have h3 := congrArg Subtype.val hwz
      rw [hkz] at h3
      exact ((ZFSet.pair_inj.1 h3).2).symm
    have hyl : y ⊆ vonNeumann l := by
      refine (Ordinal.toZFSet_subset_vonNeumann (κ j)).trans
        (vonNeumann_subset_of_le (h1.lt j).le)
    have h4 := hk y' hyl
    have h5 : (k y').1 ∩ vonNeumann l = y := by
      rw [hky]
      ext v
      rw [ZFSet.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hyl h⟩⟩
    rw [h5] at h4
    exact (h1.crit j).2 h4
  · exfalso
    have := i.2
    have := j.2
    have : i.1 < j.1 := hij
    omega
