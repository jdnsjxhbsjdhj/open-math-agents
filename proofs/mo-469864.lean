import OMAStatements.S_mo_469864

open OMA.S_mo_469864

namespace BoundedChoice

variable {L : ℕ → Type} {k : ℕ} {D V : Type}

def impF (p q : FO L k V) : FO L k V := .neg (.conj p (.neg q))

def allBlock (p : FO L k (Fin k ⊕ V)) : FO L k V := .neg (.block (.neg p))

def sameSet (p q : FO L k (Option V)) : FO L k V :=
  .neg (.ex (.neg (.conj (impF p q) (impF q p))))

def listed (xs : Fin k → V) : FO L k (Option V) :=
  .any fun i => .eq (some (xs i)) none

lemma imp_eval (M : Rel L D) (t : Table k D) (p q : FO L k V) (v : V → D) :
    (impF p q).eval M t v ↔ (p.eval M t v → q.eval M t v) := by
  simp only [impF, FO.eval, not_and, not_not]

lemma block_eval (M : Rel L D) (t : Table k D) (p : FO L k (Fin k ⊕ V)) (v : V → D) :
    (allBlock p).eval M t v ↔ ∀ a, p.eval M t (Sum.elim a v) := by
  simp only [allBlock, FO.eval, not_exists, not_not]

lemma same_eval (M : Rel L D) (t : Table k D) (p q : FO L k (Option V)) (v : V → D) :
    (sameSet p q).eval M t v ↔
      {y | p.eval M t (Option.elim · y v)} = {y | q.eval M t (Option.elim · y v)} := by
  simp only [sameSet, FO.eval, not_exists, not_not, imp_eval, Set.ext_iff,
    Set.mem_ofPred_eq, iff_iff_implies_and_implies]

lemma listed_set (M : Rel L D) (t : Table k D) (xs : Fin k → V) (v : V → D) :
    {y | (listed xs).eval M t (Option.elim · y v)} = Set.range (v ∘ xs) := by
  ext y
  simp only [Set.mem_ofPred_eq, listed, FO.eval, Set.mem_range]
  rfl

-- 第一条要求输出属于输入数组，第二条要求输出只依赖数组的值域。
def laws (k : ℕ) : FO (fun _ => Empty) k Empty :=
  .conj (allBlock (.any fun i => .app Sum.inl (.inl i)))
    (allBlock (allBlock
      (impF (sameSet (listed (Sum.inr ∘ Sum.inl)) (listed Sum.inl))
        (.ex (.conj (.app (some ∘ Sum.inr ∘ Sum.inl) none)
                    (.app (some ∘ Sum.inl) none))))))

lemma laws_iff (t : Table k D) :
    Satisfies (laws k) t ↔ (∀ a, t.app a ∈ Set.range a) ∧
      ∀ a b, Set.range a = Set.range b → t.app a = t.app b := by
  simp only [Satisfies, laws, FO.eval, block_eval, imp_eval, same_eval, listed_set]
  change ((∀ a : Fin k → D, ∃ i, t.app a = a i) ∧
    (∀ a b, Set.range a = Set.range b → ∃ z, t.app a = z ∧ t.app b = z)) ↔ _
  constructor
  · rintro ⟨hm, he⟩
    constructor
    · intro a
      obtain ⟨i, hi⟩ := hm a
      exact ⟨i, hi.symm⟩
    · intro a b h
      obtain ⟨z, ha, hb⟩ := he a b h
      exact ha.trans hb.symm
  · rintro ⟨hm, he⟩
    constructor
    · intro a
      obtain ⟨i, hi⟩ := hm a
      exact ⟨i, hi.symm⟩
    · exact fun a b h => ⟨t.app b, he a b h, rfl⟩

def tab (k : ℕ) (e : Set D → D) : Table k D := ⟨e ∅, fun a => e (Set.range a)⟩

lemma tab_laws (hk : 0 < k) (e : Set D → D) (he : IsChoice e) :
    Satisfies (laws k) (tab k e) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (laws_iff _).mpr ⟨fun a => he _ (Set.range_nonempty a), fun _ _ h => congrArg e h⟩

lemma extend_table (hk : 0 < k) (t : Table k D) (ht : Satisfies (laws k) t) :
    ∃ e : Set D → D, IsChoice e ∧ tab k e = t := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hm, he⟩ := (laws_iff _).mp ht
  have spec : ∀ s : Set D, ∃ x : D, (s.Nonempty → x ∈ s) ∧
      (s = ∅ → x = t.point) ∧ ∀ a, s = Set.range a → x = t.app a := by
    intro s
    by_cases hs : s.Nonempty
    · by_cases ha : ∃ a : Fin k → D, s = Set.range a
      · obtain ⟨a, rfl⟩ := ha
        exact ⟨t.app a, fun _ => hm a, fun h => (hs.ne_empty h).elim, he a⟩
      · obtain ⟨x, hx⟩ := hs
        exact ⟨x, fun _ => hx, fun h => ((Set.nonempty_of_mem hx).ne_empty h).elim,
          fun a h => (ha ⟨a, h⟩).elim⟩
    · refine ⟨t.point, fun h => (hs h).elim, fun _ => rfl, ?_⟩
      intro a ha
      exact (hs (ha.symm ▸ Set.range_nonempty a)).elim
  choose e h using spec
  refine ⟨e, fun s => (h s).1, ?_⟩
  exact congrArg₂ Table.mk ((h ∅).2.1 rfl) (funext fun a => (h _).2.2 a rfl)

-- 消去一次 ε。非空时用一组新变量恰好枚举满足 p 的元素。
def graph (x : V) (p : FO L k (Option V)) : FO L k V :=
  .neg (.conj (.neg (.conj (.neg (.ex p)) (.point x)))
    (.neg (.block (.conj
      (sameSet (.sub (Option.map Sum.inr) p) (listed Sum.inl))
      (.app Sum.inl (.inr x))))))

lemma graph_eval (M : Rel L D) (e : Set D → D) (v : V → D) (x : V)
    (p : FO L k (Option V)) (s : Set D)
    (hp : ∀ y, p.eval M (tab k e) (Option.elim · y v) ↔ y ∈ s)
    (hs : s = ∅ ∨ ∃ a : Fin k → D, s = Set.range a) :
    (graph x p).eval M (tab k e) v ↔ e s = v x := by
  have h0 : (¬∃ y, p.eval M (tab k e) (Option.elim · y v)) ↔ s = ∅ := by
    simp only [hp]
    exact Set.not_nonempty_iff_eq_empty
  have h1 (a : Fin k → D) :
      {y | p.eval M (tab k e)
        ((fun o => Option.elim o y (Sum.elim a v)) ∘ Option.map Sum.inr)} = s := by
    ext y
    have hv : (fun o => Option.elim o y (Sum.elim a v)) ∘ Option.map Sum.inr =
        (fun o => Option.elim o y v) := by
      funext o
      cases o <;> rfl
    simp only [Set.mem_ofPred_eq, hv, hp]
  simp only [graph, FO.eval, same_eval, listed_set, h0, h1]
  rw [not_and_or, not_not, not_not]
  change (s = ∅ ∧ e ∅ = v x ∨
    ∃ a : Fin k → D, s = Set.range a ∧ e (Set.range a) = v x) ↔ _
  constructor
  · rintro (⟨rfl, h⟩ | ⟨a, rfl, h⟩) <;> exact h
  · intro h
    rcases hs with h0' | ⟨a, ha⟩
    · exact Or.inl ⟨h0', h0' ▸ h⟩
    · exact Or.inr ⟨a, ha, ha ▸ h⟩

def encode : {V : Type} → EF L k V → FO L k V
  | _, .eq x y => .eq x y
  | _, .rel r xs => .rel r xs
  | _, .neg p => .neg (encode p)
  | _, .conj p q => .conj (encode p) (encode q)
  | _, .ex p => .ex (encode p)
  | _, .block p => .block (encode p)
  | _, .any ps => .any fun i => encode (ps i)
  | _, .sub f p => .sub f (encode p)
  | _, .pick x p => graph x (encode p)

lemma encode_eval (M : Rel L D) (e : Set D → D) (p : EF L k V) (v : V → D)
    (hb : p.Bounded M e v) :
    (encode p).eval M (tab k e) v ↔ p.eval M e v := by
  induction p <;> simp only [encode, EF.Bounded, FO.eval, EF.eval] at hb ⊢
  case neg p ih => exact not_congr (ih v hb)
  case conj p q ih jh => exact and_congr (ih v hb.1) (jh v hb.2)
  case ex p ih => exact exists_congr fun y => ih _ (hb y)
  case block p ih => exact exists_congr fun a => ih _ (hb a)
  case any ps ih => exact exists_congr fun i => ih i v (hb i)
  case sub f p ih => exact ih _ hb
  case pick x p ih =>
    exact graph_eval M e v x (encode p) _ (fun y => ih _ (hb.1 y)) hb.2

-- 反向翻译：常量查询空集，函数查询元组的值域。
def decode : {V : Type} → FO L k V → EF L k V
  | _, .eq x y => .eq x y
  | _, .rel r xs => .rel r xs
  | _, .neg p => .neg (decode p)
  | _, .conj p q => .conj (decode p) (decode q)
  | _, .ex p => .ex (decode p)
  | _, .block p => .block (decode p)
  | _, .any ps => .any fun i => decode (ps i)
  | _, .sub f p => .sub f (decode p)
  | _, .point x => .pick x (.neg (.eq none none))
  | _, .app xs x => .pick x (.any fun i => .eq (some (xs i)) none)

lemma decode_eval (M : Rel L D) (e : Set D → D) (p : FO L k V) (v : V → D) :
    (decode p).Bounded M e v ∧
      ((decode p).eval M e v ↔ p.eval M (tab k e) v) := by
  induction p <;> simp only [decode, EF.Bounded, FO.eval, EF.eval]
  case eq => exact ⟨trivial, trivial⟩
  case rel => exact ⟨trivial, trivial⟩
  case neg p ih => exact ⟨(ih v).1, not_congr (ih v).2⟩
  case conj p q ih jh =>
    exact ⟨⟨(ih v).1, (jh v).1⟩, and_congr (ih v).2 (jh v).2⟩
  case ex p ih => exact ⟨fun y => (ih _).1, exists_congr fun y => (ih _).2⟩
  case block p ih => exact ⟨fun a => (ih _).1, exists_congr fun a => (ih _).2⟩
  case any ps ih => exact ⟨fun i => (ih i v).1, exists_congr fun i => (ih i v).2⟩
  case sub f p ih => exact ih _
  case point x => simp [tab]
  case app xs x =>
    exact ⟨⟨fun _ _ => trivial, Or.inr ⟨v ∘ xs, rfl⟩⟩, Iff.rfl⟩

end BoundedChoice

open BoundedChoice

theorem OMA.solution : type_of% @OMA.S_mo_469864.main := by
  intro k hk
  refine ⟨laws k, ?_⟩
  intro L K
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨encode p, ?_⟩
    intro D _ _ M
    have compare (t : Table k D) (ht : Satisfies (laws k) t) :
        K D M ↔ (encode p).eval M t Empty.elim := by
      obtain ⟨e, he, rfl⟩ := extend_table hk t ht
      obtain ⟨hb, hv⟩ := hp D M e he
      exact hv.trans (encode_eval M e p _ hb).symm
    have available : ∃ t : Table k D, Satisfies (laws k) t := by
      classical
      refine ⟨tab k (fun s => Classical.epsilon (fun x => x ∈ s)), tab_laws hk _ ?_⟩
      intro s hs
      exact Classical.epsilon_spec hs
    obtain ⟨t₀, ht₀⟩ := available
    constructor
    · constructor
      · exact fun h => ⟨t₀, ht₀, (compare t₀ ht₀).mp h⟩
      · rintro ⟨t, ht, h⟩
        exact (compare t ht).mpr h
    · exact ⟨fun h t ht => (compare t ht).mp h,
        fun h => (compare t₀ ht₀).mpr (h t₀ ht₀)⟩
  · rintro ⟨q, hq⟩
    refine ⟨decode q, ?_⟩
    intro D _ _ M e he
    obtain ⟨hb, hv⟩ := decode_eval M e q Empty.elim
    obtain ⟨hex, hall⟩ := hq D M
    have ht := tab_laws hk e he
    refine ⟨hb, ?_, ?_⟩
    · exact fun h => hv.mpr (hall.mp h _ ht)
    · exact fun h => hex.mpr ⟨tab k e, ht, hv.mp h⟩
