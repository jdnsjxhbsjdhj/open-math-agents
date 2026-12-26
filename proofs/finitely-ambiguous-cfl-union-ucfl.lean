import OMAStatements.S_finitely_ambiguous_cfl_union_ucfl
import Mathlib

/-!
# A two-ambiguous CFL outside every finite union of unambiguous CFLs

Credit: @mjkang-estrella

Negative answer to Klaus Wich's question, dissertation §9.3(iv)
https://elib.uni-stuttgart.de/server/api/core/bitstreams/74e202db-c2eb-4445-adda-b37d212cd09f/content
Formal statement by @sbkoth. This is an independent construction and proof.

Use the binary words u 1 0^a 1 v where u and v have even lengths
and |u| + |v| = 2a. Once the first distinguished separator is given,
there is only one derivation. Its position is in [0,2a], and any two
possible positions differ by at least a+1. Thus ambiguity is at most two.

For a purported finite cover, choose more interior gaps than grammars.
Test one word per gap, with that gap the unique witness and all other
interior gaps shorter by the same large highly divisible amount D.
Some grammar accepts two test words, for gaps i and j.

In the parse of the i-word, mark gap j. A repeated node label gives a
context which grows j and at most one other gap. Pumping far enough
shows that a witness for the pumped word had to be one for the original
word too, by congruence modulo the number of pumps. Thus the context
grows i by d and j by 2d. We arrange d divides D. Pump D/d times.
Doing this in both directions produces the very same word. If the two
parses agree then both contexts can be pumped together, which is
impossible as neither i nor j can grow at the required rate.

All pumping and uniqueness arguments are proved here for the stated
leftmost derivations. In particular, insertion sites record separator
counts on both sides, survive other insertions, and are uniquely
determined by the list of rule indices.
-/

namespace OMA.S_finitely_ambiguous_cfl_union_ucfl
namespace Blocks
noncomputable section
open scoped Classical

abbrev Word := List ℕ
abbrev Form := List EncSym
abbrev Rules := List EncRule
abbrev Site := Form × ℕ × ℕ
abbrev Sites := Finset Site

/-- Count the separators. -/
def bars (w : Word) : ℕ := w.count 1

@[simp] theorem bars_nil : bars [] = 0 := rfl
@[simp] theorem bars_cons (a : ℕ) (w : Word) :
    bars (a :: w) = (if a = 1 then 1 else 0) + bars w := by
  simp [bars, List.count_cons, Nat.add_comm]

@[simp] theorem bars_append (v w : Word) : bars (v ++ w) = bars v + bars w := by
  simp [bars]

/-- Each node scans a sentential form. Record the node and the numbers of
separators seen at entry and exit. These are precisely the sites at which
we will be able to insert contexts. -/
inductive Parse (R : Rules) : Form → Word → Word → ℕ → Sites → Prop
  | nil (l : ℕ) : Parse R [] [] [] l {( [], l, l)}
  | term {s ds w l S} (a : ℕ)
      (p : Parse R s ds w (l + if a = 1 then 1 else 0) S) :
      Parse R (.inl a :: s) ds (a :: w) l (insert (.inl a :: s, l, l + bars (a :: w)) S)
  | node {A s ds es w v l S T} (i : ℕ) (hi : i < R.length) (e : R[i].1 = A)
      (p : Parse R R[i].2 ds w l S) (q : Parse R s es v (l + bars w) T) :
      Parse R (.inr A :: s) (i :: (ds ++ es)) (w ++ v) l
        (insert (.inr A :: s, l, l + bars (w ++ v)) (S ∪ T))

variable {R : Rules} {s t : Form} {ds es w v : Word} {l : ℕ} {S T : Sites}

theorem Parse.unique (p : Parse R s ds w l S) :
    ∀ {es v T}, Parse R s es v l T → ∀ (a b : Word), ds ++ a = es ++ b →
      ds = es ∧ w = v ∧ S = T ∧ a = b := by
  induction p with
  | nil =>
    intro es v T q
    cases q
    simp
  | term i p ih =>
    intro es v T q a b h
    cases q with
    | term _ r =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih r a b h
      exact ⟨rfl, rfl, rfl, rfl⟩
  | @node A s ds es w v l S T i hi e p q ih jh =>
    intro fs u U h a b eq
    cases h with
    | @node _ _ dt et wt vt _ St Tt k hk _ pt qt =>
      simp only [List.cons_append, List.cons.injEq, List.append_assoc] at eq
      obtain ⟨rfl, eq⟩ := eq
      obtain ⟨rfl, rfl, rfl, e⟩ := ih pt _ _ eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := jh qt _ _ e
      exact ⟨rfl, rfl, rfl, rfl⟩

def Reads (R : Rules) (s : Form) (ds w : Word) (l : ℕ) : Prop :=
  ∃ S, Parse R s ds w l S

theorem split_read (s : Form) (h : Reads R (s ++ t) ds w l) :
    ∃ fs gs a b, ds = fs ++ gs ∧ w = a ++ b ∧
      Reads R s fs a l ∧ Reads R t gs b (l + bars a) := by
  induction s generalizing ds w l with
  | nil => exact ⟨[], ds, [], w, rfl, rfl, ⟨_, .nil l⟩, by simpa using h⟩
  | cons i s ih =>
    obtain ⟨S, h⟩ := h
    cases i with
    | inl a =>
      cases h with
      | term _ p =>
        obtain ⟨fs, gs, x, y, rfl, rfl, ⟨_, f⟩, g⟩ := ih ⟨_, p⟩
        exact ⟨fs, gs, a :: x, y, rfl, rfl, ⟨_, .term a f⟩, by simpa [Nat.add_assoc] using g⟩
    | inr A =>
      cases h with
      | @node _ _ d _ z _ _ _ _ i hi e p q =>
        obtain ⟨fs, gs, x, y, rfl, rfl, ⟨_, f⟩, g⟩ := ih ⟨_, q⟩
        exact ⟨i :: (d ++ fs), gs, z ++ x, y, by simp, by simp,
          ⟨_, .node i hi e p f⟩, by simpa [Nat.add_assoc] using g⟩

theorem read_letters (v : Word) (l : ℕ) : Reads R (v.map Sum.inl) [] v l := by
  induction v generalizing l with
  | nil => exact ⟨_, .nil l⟩
  | cons a v ih => exact ⟨_, .term a (ih _).choose_spec⟩

theorem read_step (step : LeftmostStep R s l t) :
    ∀ {ds w r}, Reads R t ds w r → Reads R s (l :: ds) w r := by
  cases step with
  | apply u i hi v =>
    induction u with
    | nil =>
      intro ds w r h
      simp only [List.map_nil, List.nil_append] at h ⊢
      obtain ⟨_, _, _, _, rfl, rfl, ⟨_, p⟩, ⟨_, q⟩⟩ := split_read _ h
      exact ⟨_, .node _ hi rfl p q⟩
    | cons a u ih =>
      rintro ds w r ⟨_, p⟩
      cases p with
      | term _ q => exact ⟨_, .term a (ih ⟨_, q⟩).choose_spec⟩

theorem read_of_deriv (h : IsLeftmostDeriv R ds s t) :
    t = w.map Sum.inl → Reads R s ds w l := by
  induction h with
  | nil =>
    rintro rfl
    exact read_letters _ _
  | cons _ _ _ _ _ st _ ih =>
    intro e
    exact read_step st (ih e)

theorem deriv_add (p : IsLeftmostDeriv R ds s t)
    (q : IsLeftmostDeriv R es t u) : IsLeftmostDeriv R (ds ++ es) s u := by
  induction p with
  | nil => exact q
  | cons _ _ _ _ _ h _ ih => exact .cons _ _ _ _ _ h (ih q)

theorem Parse.deriv (p : Parse R s ds w l S) (u : Word) (v : Form) :
    IsLeftmostDeriv R ds (u.map Sum.inl ++ s ++ v) ((u ++ w).map Sum.inl ++ v) := by
  induction p generalizing u v with
  | nil =>
    simp only [List.append_nil]
    exact .nil _
  | term a _ ih =>
    simpa [List.append_assoc] using ih (u ++ [a]) v
  | @node A s d e x y l S T i hi eq p q ih jh =>
    subst A
    simp only [List.append_assoc, List.cons_append]
    refine .cons _ _ _ _ _ (.apply u i hi (s ++ v)) ?_
    apply deriv_add
    · simpa only [List.append_assoc] using ih u (s ++ v)
    · simpa only [List.append_assoc] using jh (u ++ x) v

theorem read_iff {G : EncCFG} : ds ∈ leftmostDerivs G w ↔
    Reads G.rules [.inr G.start] ds w 0 := by
  constructor
  · intro h
    exact read_of_deriv h rfl
  · rintro ⟨_, p⟩
    change IsLeftmostDeriv _ _ _ _
    simpa using p.deriv [] []

abbrev Vec := ℕ → ℕ

def gap (i : ℕ) : Vec := fun j => if j = i then 1 else 0

def row (l : ℕ) : Word → Vec
  | [] => 0
  | a :: w => (if a = 1 then 0 else gap l) + row (l + if a = 1 then 1 else 0) w

@[simp] theorem row_nil (l : ℕ) : row l [] = 0 := rfl
@[simp] theorem row_one (l : ℕ) (w : Word) : row l (1 :: w) = row (l+1) w := by
  simp [row]
@[simp] theorem row_zero (l : ℕ) (w : Word) : row l (0 :: w) = gap l + row l w := by
  simp [row]

theorem row_append (l : ℕ) (v w : Word) :
    row l (v ++ w) = row l v + row (l + bars v) w := by
  induction v generalizing l with
  | nil => simp
  | cons a v ih => simp only [List.cons_append, row, ih, bars_cons, add_assoc]

theorem row_range (w : Word) (l i : ℕ) (h : i < l ∨ l + bars w < i) :
    row l w i = 0 := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    rw [bars_cons] at h
    simp only [row, Pi.add_apply]
    rw [ih _ (by split_ifs at * <;> omega)]
    split_ifs with ha
    · rfl
    · simp [gap, show i ≠ l by omega]

theorem row_total (v w : Word) (l : ℕ) (e : bars v = bars w)
    (h : row l v = row l w) (hv : ∀ i ∈ v, i ≤ 1) (hw : ∀ i ∈ w, i ≤ 1) :
    v = w := by
  induction v generalizing l w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hb := hw b (by simp)
      have hl := congrFun h l
      interval_cases b <;> simp [gap] at e hl <;> omega
  | cons a v ih =>
    have ha := hv a (by simp)
    have hv' : ∀ i ∈ v, i ≤ 1 := fun i hi => hv i (by simp [hi])
    cases w with
    | nil =>
      have hl := congrFun h l
      interval_cases a <;> simp [gap] at e hl
    | cons b w =>
      have hb := hw b (by simp)
      have hw' : ∀ i ∈ w, i ≤ 1 := fun i hi => hw i (by simp [hi])
      have hl := congrFun h l
      interval_cases a <;> interval_cases b
      · simp at e h
        rw [ih w l e h hv' hw']
      · simp [gap, row_range w (l+1) l (by omega)] at hl
      · simp [gap, row_range v (l+1) l (by omega)] at hl; omega
      · simp at e h
        rw [ih w (l+1) e h hv' hw']

def zeros (n : ℕ) : Word := List.replicate n 0

@[simp] theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]
@[simp] theorem zeros_bars (n : ℕ) : bars (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change bars (0 :: zeros n) = 0; simp [ih]
@[simp] theorem zeros_row (l n : ℕ) : row l (zeros n) = n • gap l := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    change row l (0 :: zeros n) = _
    rw [row_zero, ih, succ_nsmul, add_comm]

theorem row_unary (w : Word) (l : ℕ) (h : bars w = 0) (i : ℕ) (hi : i ≠ l) :
    row l w i = 0 := row_range w l i (by omega)

/-- Filling the hole of a context keeps the sites of the new tree and
adds the same vector of gap lengths. -/
def Plug (R : Rules) (o a : Site) (d : Vec) : Prop :=
  ∀ {ds w S}, Parse R a.1 ds w a.2.1 S → a.2.1 + bars w = a.2.2 →
    ∃ es v T, Parse R o.1 es v o.2.1 T ∧ o.2.1 + bars v = o.2.2 ∧
      row o.2.1 v = d + row a.2.1 w ∧ S ⊆ T

theorem Plug.refl (R : Rules) (a : Site) : Plug R a a 0 := by
  intro ds w S h e
  exact ⟨ds, w, S, h, e, by simp, Finset.Subset.refl _⟩

theorem Plug.trans {o a b : Site} {d e : Vec} (p : Plug R o a d) (q : Plug R a b e) :
    Plug R o b (d + e) := by
  intro ds w S h r
  obtain ⟨_, _, _, h', r', c', s'⟩ := q h r
  obtain ⟨_, _, _, h'', r'', c'', s''⟩ := p h' r'
  exact ⟨_, _, _, h'', r'', by rw [c'', c', add_assoc], s'.trans s''⟩

/-- A context inside the parse. Only the left and right margins of a
zero-separator-growth context can be nonzero. -/
structure Link (R : Rules) (o a : Site) (d : Vec) : Prop where
  fill : Plug R o a d
  left : o.2.1 ≤ a.2.1
  right : a.2.2 ≤ o.2.2
  supp : ∀ i, i < o.2.1 ∨ o.2.2 < i ∨ (a.2.1 < i ∧ i < a.2.2) → d i = 0

theorem Link.trans {o a b : Site} {d e : Vec} (p : Link R o a d) (q : Link R a b e) :
    Link R o b (d + e) := by
  refine ⟨Plug.trans p.fill q.fill, p.left.trans q.left, q.right.trans p.right, ?_⟩
  intro i h
  have := p.left
  have := p.right
  have := q.left
  have := q.right
  rw [Pi.add_apply, p.supp i (by omega), q.supp i (by omega), Nat.zero_add]

def tag (s : Form) (l : ℕ) (w : Word) : Site := (s,l,l + bars w)

theorem link_letter (R : Rules) (a : ℕ) (l : ℕ) (s : Form) (w : Word) :
    Link R (tag (.inl a :: s) l (a :: w)) (tag s (l + if a = 1 then 1 else 0) w)
      (if a = 1 then 0 else gap l) := by
  unfold tag
  constructor
  · intro ds x S p e
    simp only at p e
    have ee : bars x = bars w := by omega
    refine ⟨_, _, _, .term a p, ?_, ?_, Finset.subset_insert _ _⟩
    · simp [ee]
    · simp only [row]
  · exact Nat.le_add_right _ _
  · simp [Nat.add_assoc]
  · intro i h
    simp only [bars_cons] at h
    split_ifs with ha
    · rfl
    · simp [gap, show i ≠ l by omega]

theorem link_first {A : ℕ} {i : ℕ} (hi : i < R.length) (e : R[i].1 = A)
    (q : Parse R s es v (l + bars w) T) :
    Link R (tag (.inr A :: s) l (w ++ v)) (tag R[i].2 l w) (row (l + bars w) v) := by
  unfold tag
  constructor
  · intro fs x U p eq
    simp only at p eq
    have ee : bars x = bars w := by omega
    refine ⟨_, _, _, .node i hi e p (by rw [ee]; exact q), ?_, ?_, ?_⟩
    · simp [ee]
    · simp only [row_append, ee, add_comm]
    · exact (Finset.subset_union_left).trans (Finset.subset_insert _ _)
  · exact le_rfl
  · simp
  · intro j h
    simp only [bars_append] at h
    exact row_range _ _ _ (by omega)

theorem link_rest {A : ℕ} {i : ℕ} (hi : i < R.length) (e : R[i].1 = A)
    (p : Parse R R[i].2 ds w l S) (s : Form) (v : Word) :
    Link R (tag (.inr A :: s) l (w ++ v)) (tag s (l + bars w) v) (row l w) := by
  unfold tag
  constructor
  · intro fs x U q eq
    simp only at q eq
    have ee : bars x = bars v := by omega
    refine ⟨_, _, _, .node i hi e p q, ?_, ?_, ?_⟩
    · simp [ee]
    · simp only [row_append]
    · exact (Finset.subset_union_right).trans (Finset.subset_insert _ _)
  · exact Nat.le_add_right _ _
  · simp [Nat.add_assoc]
  · intro j h
    simp only [bars_append] at h
    exact row_range _ _ _ (by omega)

theorem Parse.down {a : Site} (p : Parse R s ds w l S) (mem : a ∈ S) :
    ∃ d, Link R (tag s l w) a d := by
  induction p with
  | nil =>
    obtain rfl := Finset.mem_singleton.mp mem
    exact ⟨0, Plug.refl _ _, le_rfl, le_rfl, fun _ _ => rfl⟩
  | @term s ds w l S b p ih =>
    rcases Finset.mem_insert.mp mem with rfl | m
    · exact ⟨0, Plug.refl _ _, le_rfl, le_rfl, fun _ _ => rfl⟩
    obtain ⟨_, f⟩ := ih m
    exact ⟨_, (link_letter R b l s w).trans f⟩
  | @node A s ds es w v l S T i hi e p q ih jh =>
    rcases Finset.mem_insert.mp mem with rfl | m
    · exact ⟨0, Plug.refl _ _, le_rfl, le_rfl, fun _ _ => rfl⟩
    rcases Finset.mem_union.mp m with m | m
    · obtain ⟨_, f⟩ := ih m
      exact ⟨_, (link_first hi e q).trans f⟩
    · obtain ⟨_, f⟩ := jh m
      exact ⟨_, (link_rest hi e p s v).trans f⟩

theorem Parse.pump {a : Site} {d : Vec} (p : Parse R s ds w l S) (mem : a ∈ S)
    (f : Plug R a a d) :
    ∃ es v T, Parse R s es v l T ∧ bars v = bars w ∧ row l v = d + row l w ∧ S ⊆ T := by
  induction p with
  | nil =>
    obtain rfl := Finset.mem_singleton.mp mem
    obtain ⟨_, _, _, g, r, c, t⟩ := f (.nil _) rfl
    exact ⟨_, _, _, g, Nat.add_left_cancel r, c, t⟩
  | @term s ds w l S b p ih =>
    rcases Finset.mem_insert.mp mem with rfl | m
    · obtain ⟨_, _, _, g, r, c, t⟩ := f (.term b p) rfl
      exact ⟨_, _, _, g, Nat.add_left_cancel r, c, t⟩
    obtain ⟨_, _, _, g, r, c, t⟩ := ih m
    exact ⟨_, _, _, .term b g, by simp [r], by rw [row, row, c, add_left_comm],
      by simp only [bars_cons, r]; exact Finset.insert_subset_insert _ t⟩
  | @node A s ds es w v l S T i hi e p q ih jh =>
    rcases Finset.mem_insert.mp mem with rfl | m
    · obtain ⟨_, _, _, g, r, c, t⟩ := f (.node i hi e p q) rfl
      exact ⟨_, _, _, g, Nat.add_left_cancel r, c, t⟩
    rcases Finset.mem_union.mp m with m | m
    · obtain ⟨_, w', _, g, r, c, t⟩ := ih m
      have q' : Parse R s es v (l + bars w') T := by rwa [r]
      refine ⟨_, _, _, .node i hi e g q', by simp [r], ?_, ?_⟩
      · rw [row_append, row_append, r, c, add_assoc]
      · simp only [bars_append, r]
        exact Finset.insert_subset_insert _ (Finset.union_subset_union t (Finset.Subset.refl _))
    · obtain ⟨_, _, _, g, r, c, t⟩ := jh m
      refine ⟨_, _, _, .node i hi e p g, by simp [r], ?_, ?_⟩
      · rw [row_append, row_append, c, add_left_comm]
      · simp only [bars_append, r]
        exact Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.Subset.refl _) t)

theorem Parse.many {a : Site} {d : Vec} (p : Parse R s ds w l S) (mem : a ∈ S)
    (f : Plug R a a d) (n : ℕ) :
    ∃ es v T, Parse R s es v l T ∧ bars v = bars w ∧ row l v = n • d + row l w ∧ S ⊆ T := by
  induction n with
  | zero => exact ⟨_, _, _, p, rfl, by simp, Finset.Subset.refl _⟩
  | succ n ih =>
    obtain ⟨_, _, _, g, r, c, t⟩ := ih
    obtain ⟨_, _, _, g', r', c', t'⟩ := g.pump (t mem) f
    exact ⟨_, _, _, g', r'.trans r, by rw [c', c, succ_nsmul, add_assoc, add_left_comm],
      t.trans t'⟩

def Grow (R : Rules) (S : Sites) (j : ℕ) : Prop :=
  ∃ a ∈ S, ∃ d, Link R a a d ∧ 0 < d j

theorem Grow.mono {j : ℕ} (h : Grow R S j) (st : S ⊆ T) : Grow R T j := by
  obtain ⟨a, ha, e⟩ := h
  exact ⟨a, st ha, e⟩

theorem room {o : Site} {d : Vec} {j : ℕ} (p : Parse R s ds w l S)
    (link : Link R o (tag s l w) d) (st : S ⊆ T) (mem : o ∈ T) (pos : 0 < d j)
    (h : ¬ Grow R T j) : 2 * 2 ^ S.card ≤ 2 ^ T.card := by
  have ho : o ∉ S := by
    intro m
    obtain ⟨e, q⟩ := p.down m
    exact h ⟨o, mem, d + e, link.trans q, pos.trans_le (Nat.le_add_right _ _)⟩
  have lt := Finset.card_lt_card (show S ⊂ T from ⟨st, fun bad => ho (bad mem)⟩)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) lt

theorem Parse.small (p : Parse R s ds w l S) (j : ℕ) (h : ¬ Grow R S j) :
    row l w j ≤ 2 ^ S.card := by
  induction p with
  | nil => exact Nat.zero_le _
  | @term s ds w l S b p ih =>
    have st := Finset.subset_insert (tag (.inl b :: s) l (b :: w)) S
    have bnd := ih (fun g => h (g.mono st))
    have le := Nat.pow_le_pow_right (n := 2) (by decide) (Finset.card_le_card st)
    by_cases pos : 0 < (if b = 1 then (0 : Vec) else gap l) j
    · have sm := room p (link_letter R b l s w) st (Finset.mem_insert_self _ _) pos h
      have ub : (if b = 1 then (0 : Vec) else gap l) j ≤ 1 := by
        split <;> simp [gap]; split <;> decide
      have pow : 0 < 2 ^ S.card := by positivity
      rw [row, Pi.add_apply]
      unfold tag at sm
      omega
    · rw [row, Pi.add_apply, Nat.eq_zero_of_not_pos pos, zero_add]
      exact bnd.trans le
  | @node A s ds es w v l S T i hi e p q ih jh =>
    let a := tag (.inr A :: s) l (w ++ v)
    have st : S ⊆ insert a (S ∪ T) := Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have tt : T ⊆ insert a (S ∪ T) := Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have b1 := ih (fun g => h (g.mono st))
    have b2 := jh (fun g => h (g.mono tt))
    rw [row_append, Pi.add_apply]
    change _ ≤ 2 ^ (insert a (S ∪ T)).card
    by_cases p1 : 0 < row l w j
    · by_cases p2 : 0 < row (l + bars w) v j
      · have u := room p (link_first hi e q) st (Finset.mem_insert_self _ _) p2 h
        have z := room q (link_rest hi e p s v) tt (Finset.mem_insert_self _ _) p1 h
        omega
      · rw [Nat.eq_zero_of_not_pos p2, add_zero]
        exact b1.trans (Nat.pow_le_pow_right (by decide) (Finset.card_le_card st))
    · rw [Nat.eq_zero_of_not_pos p1, zero_add]
      exact b2.trans (Nat.pow_le_pow_right (by decide) (Finset.card_le_card tt))

def forms (R : Rules) (s : Form) : Finset Form :=
  (s :: R.map Prod.snd).toFinset.biUnion (fun t => t.tails.toFinset)

def allSites (R : Rules) (s : Form) (n : ℕ) : Sites :=
  forms R s ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)

theorem mem_tail {u : EncSym} (h : u :: s ∈ forms R t) : s ∈ forms R t := by
  obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr
    ((List.suffix_cons _ _).trans ((List.mem_tails _ _).mp (List.mem_toFinset.mp h))))⟩

theorem mem_form (h : s ∈ t :: R.map Prod.snd) : s ∈ forms R t := by
  exact Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr h,
    List.mem_toFinset.mpr ((List.mem_tails _ _).mpr (List.suffix_refl _))⟩

theorem tag_in {n : ℕ} (m : s ∈ forms R t) (h : l + bars w ≤ n) :
    tag s l w ∈ allSites R t n := by
  exact Finset.mem_product.mpr ⟨m, Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by simp only [tag]; omega), Finset.mem_range.mpr (by simp only [tag]; omega)⟩⟩

theorem Parse.bound {n : ℕ} (p : Parse R s ds w l S) (m : s ∈ forms R t)
    (h : l + bars w ≤ n) : S ⊆ allSites R t n := by
  induction p with
  | nil => exact Finset.singleton_subset_iff.mpr (tag_in m h)
  | term _ _ ih =>
    refine Finset.insert_subset (tag_in m h) (ih (mem_tail m) ?_)
    rw [bars_cons] at h
    omega
  | @node A s ds es w v l S T i hi e p q ih jh =>
    refine Finset.insert_subset (tag_in m h) ?_
    rw [bars_append] at h
    exact Finset.union_subset
      (ih (mem_form (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))) (by omega))
      (jh (mem_tail m) (by omega))

def period (R : Rules) (S : Sites) (j : ℕ) : ℕ :=
  if h : Grow R S j then (Classical.choose h.choose_spec.2) j else 0

def limit (R : Rules) (s : Form) (n : ℕ) : ℕ :=
  let U := allSites R s n
  2 ^ U.card + U.powerset.sup (fun S => (Finset.range (n+1)).sup (period R S))

/-- The marked pumping lemma, with an increment supported on at most two gaps. -/
theorem Parse.loop {j n : ℕ} (p : Parse R s ds w 0 S) (h : bars w ≤ n) (hj : j ≤ n)
    (big : limit R s n < row 0 w j) :
    ∃ a ∈ S, ∃ d, Link R a a d ∧ 0 < d j ∧ d j ≤ limit R s n := by
  let U := allSites R s n
  have sub : S ⊆ U := p.bound (mem_form (by simp)) (by omega)
  have g : Grow R S j := by
    by_contra ng
    have b := (p.small j ng).trans (Nat.pow_le_pow_right (by decide) (Finset.card_le_card sub))
    exact (not_lt_of_ge (b.trans (Nat.le_add_right _ _))) big
  obtain ⟨e, pos⟩ := Classical.choose_spec g.choose_spec.2
  refine ⟨g.choose, g.choose_spec.1, _, e, pos, ?_⟩
  have he : period R S j = Classical.choose g.choose_spec.2 j := dif_pos g
  rw [← he]
  apply le_trans _ (Nat.le_add_left _ _)
  exact (Finset.le_sup (f := period R S) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (Finset.le_sup (f := fun T => (Finset.range (n+1)).sup (period R T))
      (Finset.mem_powerset.mpr sub))

def bitWord (w : Word) : Prop := ∀ i ∈ w, i ≤ 1

@[simp] theorem bit_append (v w : Word) : bitWord (v ++ w) ↔ bitWord v ∧ bitWord w := by
  simp [bitWord, or_imp, forall_and]

@[simp] theorem bit_cons (a : ℕ) (w : Word) : bitWord (a :: w) ↔ a ≤ 1 ∧ bitWord w := by
  simp [bitWord]

@[simp] theorem bit_nil : bitWord [] := by simp [bitWord]

@[simp] theorem bit_zeros (n : ℕ) : bitWord (zeros n) := by
  intro i hi
  rw [zeros, List.mem_replicate] at hi
  simp [hi.2]

theorem Reads.join (p : Reads R s ds w l) (q : Reads R t es v (l + bars w)) :
    Reads R (s ++ t) (ds ++ es) (w ++ v) l := by
  obtain ⟨S, p⟩ := p
  induction p with
  | nil => simpa using q
  | @term s d w l S a p ih =>
    rw [bars_cons, ← add_assoc] at q
    exact ⟨_, .term _ (ih q).choose_spec⟩
  | @node A s d e x y l S T i hi eq p q' ih jh =>
    rw [bars_append, ← add_assoc] at q
    simp only [List.cons_append, List.append_assoc]
    exact ⟨_, .node _ hi eq p (jh q).choose_spec⟩

theorem read_only (u : Word) (p : Reads R (u.map Sum.inl) ds w l) : ds = [] ∧ w = u := by
  obtain ⟨S, p⟩ := p
  induction u generalizing l w S with
  | nil => cases p; exact ⟨rfl, rfl⟩
  | cons a u ih =>
    cases p with
    | term _ t =>
      obtain ⟨h, rfl⟩ := ih _ t
      exact ⟨h, rfl⟩

theorem reads_var {A : ℕ} : Reads R [.inr A] ds w l ↔
    ∃ i fs, ∃ hi : i < R.length, ds = i :: fs ∧ R[i].1 = A ∧ Reads R R[i].2 fs w l := by
  constructor
  · rintro ⟨_, p⟩
    cases p with
    | node i hi e p q =>
      cases q
      simp only [List.append_nil]
      exact ⟨_, _, hi, rfl, e, _, p⟩
  · rintro ⟨i, fs, hi, rfl, e, _, p⟩
    simpa using (show Reads R [.inr A] (i :: (fs ++ [])) (w ++ []) l from
      ⟨_, .node i hi e p (.nil _)⟩)

def around (a : Word) (A : ℕ) (b : Word) : Form :=
  a.map Sum.inl ++ [.inr A] ++ b.map Sum.inl

theorem reads_around (a b : Word) (A : ℕ) :
    Reads R (around a A b) ds w l ↔
      ∃ x, w = a ++ x ++ b ∧ Reads R [.inr A] ds x (l + bars a) := by
  constructor
  · intro p
    obtain ⟨_, _, _, _, rfl, rfl, h, f⟩ := split_read _ p
    obtain ⟨rfl, rfl⟩ := read_only b f
    obtain ⟨_, _, _, _, rfl, rfl, g, d⟩ := split_read _ h
    obtain ⟨rfl, rfl⟩ := read_only a g
    simp only [List.nil_append, List.append_nil]
    exact ⟨_, rfl, d⟩
  · rintro ⟨x, rfl, p⟩
    simpa only [around, List.nil_append, List.append_nil] using
      ((read_letters a l).join p).join (read_letters b _)

/-- The root rule splits into the left and right part. Each part consumes
one separator and pairs of arbitrary bits, writing a zero on the inside
for each pair. -/
def leftR (a b : ℕ) : EncRule := (1, around [a,b] 1 [0])
def rightR (a b : ℕ) : EncRule := (2, around [0] 2 [a,b])

def rs : Rules :=
  [(0,[.inr 1, .inr 2]), (1,[.inl 1]), (2,[.inl 1]),
    leftR 0 0, leftR 0 1, leftR 1 0, leftR 1 1,
    rightR 0 0, rightR 0 1, rightR 1 0, rightR 1 1]

def exampleG : EncCFG := (2, 3, 0, rs)

theorem valid : ValidCFG exampleG := by
  unfold ValidCFG
  simp [exampleG, EncCFG.start, EncCFG.numN, EncCFG.numT, EncCFG.rules,
    rs, leftR, rightR, around, List.nodup_cons]

def enc (k : ℕ) : Word → Word
  | a :: b :: u => (if k = 3 then k + 2*a + b else k + 2*b + a) :: enc k u
  | _ => [if k = 3 then 1 else 2]

theorem left_index {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ h : 3 + 2*a + b < rs.length, rs[3 + 2*a + b] = leftR a b := by
  interval_cases a <;> interval_cases b <;> exact ⟨by decide, rfl⟩

theorem right_index {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ h : 7 + 2*a + b < rs.length, rs[7 + 2*a + b] = rightR a b := by
  interval_cases a <;> interval_cases b <;> exact ⟨by decide, rfl⟩

theorem left_case {i : ℕ} (hi : i < rs.length) (e : rs[i].1 = 1) :
    (i = 1 ∧ rs[i].2 = [.inl 1]) ∨
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ i = 3 + 2*a + b ∧ rs[i].2 = around [a,b] 1 [0] := by
  change i < 11 at hi
  interval_cases i <;> norm_num [rs,leftR,rightR] at e
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨0,0,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨0,1,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨1,0,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨1,1,by decide, by decide, rfl, rfl⟩

theorem right_case {i : ℕ} (hi : i < rs.length) (e : rs[i].1 = 2) :
    (i = 2 ∧ rs[i].2 = [.inl 1]) ∨
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ i = 7 + 2*a + b ∧ rs[i].2 = around [0] 2 [a,b] := by
  change i < 11 at hi
  interval_cases i <;> norm_num [rs,leftR,rightR] at e
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨0,0,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨0,1,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨1,0,by decide, by decide, rfl, rfl⟩
  · exact .inr ⟨1,1,by decide, by decide, rfl, rfl⟩

theorem root_case {i : ℕ} (hi : i < rs.length) (e : rs[i].1 = 0) : i = 0 := by
  change i < 11 at hi
  interval_cases i <;> norm_num [rs,leftR,rightR] at e
  rfl

def Left (u : Word) (n : ℕ) := u ++ 1 :: zeros n
def Right (v : Word) (n : ℕ) := zeros n ++ 1 :: v

theorem left_succ (a b : ℕ) (u : Word) (n : ℕ) :
    Left (a :: b :: u) (n+1) = [a,b] ++ Left u n ++ [0] := by
  have h : zeros (n+1) = zeros n ++ [0] := List.replicate_succ' ..
  simp [Left, h]

theorem right_succ (a b : ℕ) (u : Word) (n : ℕ) :
    Right (u ++ [a,b]) (n+1) = [0] ++ Right u n ++ [a,b] := by
  have h : zeros (n+1) = 0 :: zeros n := rfl
  simp [Right, h]

theorem left_sound (p : Reads rs [.inr 1] ds w l) :
    ∃ u n, bitWord u ∧ u.length = 2*n ∧ w = Left u n ∧ ds = enc 3 u := by
  induction ds generalizing l w with
  | nil =>
    obtain ⟨_, _, _, h, _⟩ := reads_var.mp p
    contradiction
  | cons i ds ih =>
    obtain ⟨_, _, hi, h, e, q⟩ := reads_var.mp p
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rcases left_case hi e with ⟨rfl, r⟩ | ⟨a,b,ha,hb,rfl,r⟩
    · rw [r] at q
      obtain ⟨rfl, rfl⟩ := read_only [1] q
      exact ⟨[],0,bit_nil,rfl,rfl,rfl⟩
    · rw [r, reads_around] at q
      obtain ⟨_, rfl, z⟩ := q
      obtain ⟨u,n,hu,eu,rfl,rfl⟩ := ih z
      exact ⟨a :: b :: u,n+1,by simp [ha,hb,hu],by simp [eu]; omega, (left_succ ..).symm,rfl⟩

theorem right_sound (p : Reads rs [.inr 2] ds w l) :
    ∃ u n, bitWord u ∧ u.length = 2*n ∧ w = Right u n ∧ ds = enc 7 u.reverse := by
  induction ds generalizing l w with
  | nil =>
    obtain ⟨_, _, _, h, _⟩ := reads_var.mp p
    contradiction
  | cons i ds ih =>
    obtain ⟨_, _, hi, h, e, q⟩ := reads_var.mp p
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rcases right_case hi e with ⟨rfl, r⟩ | ⟨a,b,ha,hb,rfl,r⟩
    · rw [r] at q
      obtain ⟨rfl, rfl⟩ := read_only [1] q
      exact ⟨[],0,bit_nil,rfl,rfl,rfl⟩
    · rw [r, reads_around] at q
      obtain ⟨_, rfl, z⟩ := q
      obtain ⟨u,n,hu,eu,rfl,rfl⟩ := ih z
      refine ⟨u ++ [a,b],n+1,by simp [ha,hb,hu],by simp [eu]; omega, (right_succ ..).symm, ?_⟩
      simp [enc]

theorem left_gen (u : Word) (n : ℕ) (hu : bitWord u) (eu : u.length = 2*n) (l : ℕ) :
    ∃ ds, Reads rs [.inr 1] ds (Left u n) l := by
  induction n generalizing u l with
  | zero =>
    obtain rfl : u = [] := by simpa using eu
    exact ⟨[1], reads_var.mpr ⟨1, [], by decide, rfl, rfl, read_letters [1] l⟩⟩
  | succ n ih =>
    obtain _ | ⟨a, _ | ⟨b, u⟩⟩ := u <;> simp only [List.length_nil, List.length_cons] at eu
    · omega
    · omega
    rw [bit_cons, bit_cons] at hu
    obtain ⟨h, e⟩ := left_index hu.1 hu.2.1
    obtain ⟨ds, p⟩ := ih u hu.2.2 (by omega) (l + bars [a,b])
    exact ⟨_, reads_var.mpr ⟨_, ds, h, rfl, by rw [e]; rfl, by
      rw [e]; exact (reads_around _ _ _).mpr ⟨_, left_succ .., p⟩⟩⟩

theorem right_gen (u : Word) (n : ℕ) (hu : bitWord u) (eu : u.length = 2*n) (l : ℕ) :
    ∃ ds, Reads rs [.inr 2] ds (Right u n) l := by
  induction n generalizing u l with
  | zero =>
    obtain rfl : u = [] := by simpa using eu
    exact ⟨[2], reads_var.mpr ⟨2, [], by decide, rfl, rfl, read_letters [1] l⟩⟩
  | succ n ih =>
    have hx : ∃ v a b, u = v ++ [a,b] := by
      have hh : 2 ≤ u.reverse.length := by simp; omega
      have hv : u = u.reverse.reverse := by simp
      generalize u.reverse = w at hv hh
      obtain _ | ⟨b, _ | ⟨a,v⟩⟩ := w <;> simp at hh
      exact ⟨v.reverse,a,b,by simpa using hv⟩
    obtain ⟨v,a,b,rfl⟩ := hx
    simp at hu eu
    obtain ⟨h, e⟩ := right_index hu.2.1 hu.2.2
    obtain ⟨ds, p⟩ := ih v hu.1 (by omega) (l + bars [0])
    exact ⟨_, reads_var.mpr ⟨_, ds, h, rfl, by rw [e]; rfl, by
      rw [e]; exact (reads_around _ _ _).mpr ⟨_, right_succ .., p⟩⟩⟩

def middle (u v : Word) (a : ℕ) : Word := u ++ 1 :: (zeros a ++ 1 :: v)

theorem pair_eq (u v : Word) (x y : ℕ) : Left u x ++ Right v y = middle u v (x+y) := by
  unfold Left Right middle zeros
  rw [List.replicate_add]
  simp only [List.append_assoc, List.cons_append]

theorem accepts {u v : Word} {x y : ℕ} (hu : bitWord u) (hv : bitWord v)
    (eu : u.length = 2*x) (ev : v.length = 2*y) :
    middle u v (x+y) ∈ language exampleG := by
  obtain ⟨d, a⟩ := left_gen u x hu eu 0
  obtain ⟨e, b⟩ := right_gen v y hv ev (0 + bars (Left u x))
  rw [← pair_eq]
  exact ⟨_, read_iff.mpr (reads_var.mpr ⟨0, _, by decide, rfl, rfl, a.join b⟩)⟩

theorem decomp (h : ds ∈ leftmostDerivs exampleG w) :
    ∃ u v x y, bitWord u ∧ bitWord v ∧ u.length = 2*x ∧ v.length = 2*y ∧
      w = middle u v (x+y) ∧ ds = 0 :: enc 3 u ++ enc 7 v.reverse := by
  have p : Reads rs [.inr 0] ds w 0 := read_iff.mp h
  obtain ⟨i, fs, hi, rfl, e, q⟩ := reads_var.mp p
  obtain rfl := root_case hi e
  change Reads rs ([.inr 1] ++ [.inr 2]) fs w 0 at q
  obtain ⟨_, _, _, _, rfl, rfl, a, b⟩ := split_read [.inr 1] q
  obtain ⟨u,x,hu,eu,rfl,rfl⟩ := left_sound a
  obtain ⟨v,y,hv,ev,rfl,rfl⟩ := right_sound b
  exact ⟨u,v,x,y,hu,hv,eu,ev,pair_eq ..,rfl⟩

@[simp] theorem middle_length (u v : Word) (a : ℕ) :
    (middle u v a).length = u.length + v.length + a + 2 := by
  simp [middle]; omega

theorem middle_at (u v : Word) (a : ℕ) :
    (middle u v a)[u.length]? = some 1 := by
  unfold middle
  rw [List.getElem?_append_right (by omega)]
  simp

theorem middle_gap (u v : Word) (a i : ℕ)
    (lo : u.length < i) (hi : i ≤ u.length + a) : (middle u v a)[i]? = some 0 := by
  unfold middle
  rw [List.getElem?_append_right lo.le]
  generalize he : i - u.length = b
  cases b with
  | zero => omega
  | succ b =>
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [zeros_length]; omega)]
    rw [List.getElem?_eq_getElem (by rw [zeros_length]; omega)]
    exact congrArg some (List.getElem_replicate _)

theorem spaced {u v a b : Word} {n : ℕ} (e : middle u v n = middle a b n)
    (lt : u.length < a.length) : u.length + n < a.length := by
  by_contra! h
  have p := middle_at a b n
  rw [← e, middle_gap u v n a.length lt h] at p
  contradiction

theorem two_ambiguous : IsKAmbiguous exampleG 2 := by
  intro w
  let D := leftmostDerivs exampleG w
  choose u v x y h using (fun z : D => decomp z.property)
  let f : D → Bool := fun z => decide ((u z).length ≤ x z + y z)
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨_, _, eu, ev, a, d⟩ := h i
    obtain ⟨_, _, eu', ev', b, d'⟩ := h j
    have a' := congrArg List.length a
    have b' := congrArg List.length b
    rw [middle_length] at a' b'
    have he : x j + y j = x i + y i := by omega
    rw [he] at b
    have eq := a.symm.trans b
    simp only [f, decide_eq_decide] at e
    have len : (u i).length = (u j).length := by
      rcases lt_trichotomy (u i).length (u j).length with lt | eq | gt
      · have := spaced eq lt
        omega
      · assumption
      · have := spaced eq.symm gt
        omega
    unfold middle at eq
    have hl := List.append_inj_left eq len
    have hr := List.append_inj_right eq len
    simp only [List.cons.injEq, true_and, List.append_cancel_left_eq] at hr
    exact Subtype.ext (d.trans (by rw [hl,hr,d']))
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f inj), by
    change Nat.card D ≤ 2
    simpa using Nat.card_le_card_of_injective f inj⟩

/-- Sum all gap lengths in a given range. -/
def mass (n : ℕ) (c : Vec) : ℕ := ∑ i ∈ Finset.range (n+1), c i

theorem mass_add (n : ℕ) (c d : Vec) : mass n (c + d) = mass n c + mass n d := by
  simp [mass,Finset.sum_add_distrib]

theorem mass_one {l n : ℕ} (h : l ≤ n) : mass n (gap l) = 1 := by
  simp [mass,gap,h]

theorem mass_row (w : Word) (l n : ℕ) (h : l + bars w ≤ n) :
    mass n (row l w) + bars w = w.length := by
  induction w generalizing l with
  | nil => simp [mass]
  | cons a w ih =>
    rw [bars_cons] at h
    rw [row, bars_cons, List.length_cons]
    split_ifs with e
    · rw [zero_add]
      rw [if_pos e] at h
      have := ih (l+1) (by omega)
      omega
    · rw [mass_add, mass_one (by omega), Nat.add_zero]
      have := ih l (by omega)
      omega

theorem middle_row (u v : Word) (a : ℕ) : row 0 (middle u v a) (bars u + 1) = a := by
  unfold middle
  rw [row_append, row_one, row_append, zeros_bars, zeros_row, row_one]
  simp [gap, row_range u 0 (bars u+1) (by omega),
    row_range v (bars u+1+1) (bars u+1) (by omega)]

theorem necessary (h : w ∈ language exampleG) :
    bitWord w ∧ ∃ i, 1 ≤ i ∧ i < bars w ∧ 3 * row 0 w i + 2 = mass (bars w) (row 0 w) + bars w := by
  obtain ⟨ds, d⟩ := h
  obtain ⟨u,v,x,y,hu,hv,eu,ev,rfl,_⟩ := decomp d
  refine ⟨by simp [middle,hu,hv],bars u + 1, by omega, ?_, ?_⟩
  · simp [middle]
  · rw [middle_row, mass_row _ _ _ (by omega), middle_length]
    omega

/-- Repetitions of a separator followed by zeros, and the reflected word. -/
def before (k : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => 1 :: (zeros k ++ before k n)

def after (k : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => zeros k ++ 1 :: after k n

theorem before_spec (k n : ℕ) :
    bitWord (before k n) ∧ (before k n).length = n*(k+1) ∧ bars (before k n) = n ∧
    ∀ l j, row l (before k n) j = if l < j ∧ j ≤ l+n then k else 0 := by
  induction n with
  | zero => simp [before]
  | succ n ih =>
    obtain ⟨bi,len,b,ih⟩ := ih
    refine ⟨by simp [before, bi], by simp [before,len, Nat.succ_mul]; omega,
      by simp [before,b, Nat.add_comm], ?_⟩
    intro l j
    simp only [before,row_one,row_append,zeros_row,zeros_bars,Nat.add_zero,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih,gap]
    split_ifs <;> simp <;> omega

theorem after_spec (k n : ℕ) :
    bitWord (after k n) ∧ (after k n).length = n*(k+1) ∧ bars (after k n) = n ∧
    ∀ l j, row l (after k n) j = if l ≤ j ∧ j < l+n then k else 0 := by
  induction n with
  | zero => simp [after]
  | succ n ih =>
    obtain ⟨bi,len,b,ih⟩ := ih
    refine ⟨by simp [after, bi], by simp [after,len, Nat.succ_mul]; omega,
      by simp [after,b, Nat.add_comm], ?_⟩
    intro l j
    simp only [after,row_append,row_one,zeros_row,zeros_bars,Nat.add_zero,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih,gap]
    split_ifs <;> simp <;> omega

def core (n M : ℕ) : Vec :=
  fun j => if j = 0 then 2*M-2 else if j ≤ n then 2*M-1 else 0

def base (n M i : ℕ) : Word :=
  middle (zeros (2*M-2) ++ before (2*M-1) (i-1))
    (after (2*M-1) (n-i)) (n*M-1)

theorem base_spec {n M i : ℕ} (hn : 3 ≤ n) (hm : 0 < M) (hi : 1 ≤ i) (in' : i ≤ n) :
    base n M i ∈ language exampleG ∧ bars (base n M i) = n+1 ∧
      (base n M i).length = 3*(n*M-1)+2 ∧
      row 0 (base n M i) = core n M + ((n-2)*M) • gap i := by
  obtain ⟨bu,lu,ba,ru⟩ := before_spec (2*M-1) (i-1)
  obtain ⟨bv,lv,bb,rv⟩ := after_spec (2*M-1) (n-i)
  have z : 2*M-1+1 = 2*M := by omega
  rw [z, mul_left_comm, Nat.sub_mul, one_mul] at lu
  rw [z, mul_left_comm, Nat.sub_mul] at lv
  have mn : i*M ≤ n*M := Nat.mul_le_mul_right _ in'
  have mi : M ≤ i*M := Nat.le_mul_of_pos_left _ hi
  have m2 : 2*M ≤ n*M := Nat.mul_le_mul_right _ (by omega)
  have rr : (n-2)*M = n*M - 2*M := Nat.sub_mul ..
  unfold base
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq : n*M-1 = (i*M-1)+(n*M-i*M) := by omega
    rw [eq]
    exact accepts (by simp [bu]) bv (by simp [lu]; omega) lv
  · simp [middle,ba,bb]; omega
  · simp [lu,lv]; omega
  · funext j
    unfold middle
    simp only [row_append,row_one,zeros_row,zeros_bars,bars_append,ba,ru,rv,core,gap,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,rr]
    split_ifs <;> simp <;> omega

def Takes (G : EncCFG) (w : Word) (S : Sites) : Prop :=
  ∃ ds, Parse G.rules [.inr G.start] ds w 0 S

variable {G : EncCFG} {n M i j : ℕ} {a : Site} {d : Vec}

theorem Takes.mem (p : Takes G w S) : w ∈ language G := by
  obtain ⟨ds, h⟩ := p
  exact ⟨ds, read_iff.mpr ⟨_, h⟩⟩

theorem Takes.unique (u : IsUnambiguous G) (p : Takes G w S) (q : Takes G w T) : S = T := by
  obtain ⟨ds, p⟩ := p
  obtain ⟨es, q⟩ := q
  have e : ds = es := (Set.ncard_le_one_iff (u w).1).mp (u w).2
    (read_iff.mpr ⟨_, p⟩) (read_iff.mpr ⟨_, q⟩)
  exact (p.unique q [] [] (by rw [e])).2.2.1

theorem Takes.many (p : Takes G w S) (m : a ∈ S) (f : Plug G.rules a a d) (t : ℕ) :
    ∃ v T, Takes G v T ∧ bars v = bars w ∧ row 0 v = t • d + row 0 w ∧ S ⊆ T := by
  obtain ⟨ds,h⟩ := p
  obtain ⟨_, _, _, q, e, c, h⟩ := h.many m f t
  exact ⟨_, _, ⟨_,q⟩, e, c, h⟩

theorem mass_mul (n t : ℕ) (d : Vec) : mass n (t • d) = t * mass n d := by
  simp [mass,Finset.mul_sum]

/-- Pump much farther than the original length. Reducing the required
equality modulo the number of pumps shows that the witness must already
have worked in the original word. -/
theorem ray_slope (p : ∀ t : ℕ, ∃ v ∈ language exampleG, bars v = bars w ∧
    row 0 v = t • d + row 0 w) :
    ∃ k, 1 ≤ k ∧ k < bars w ∧ 3*row 0 w k + 2 = w.length ∧
      3*d k = mass (bars w) d := by
  let t := 3 * mass (bars w) (row 0 w) + w.length + 4
  obtain ⟨v,g,b,c⟩ := p t
  obtain ⟨_,k,hk,hk',e⟩ := necessary g
  rw [b] at hk'
  rw [b,c,mass_add,mass_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
  have ub : row 0 w k ≤ mass (bars w) (row 0 w) :=
    Finset.single_le_sum (f := row 0 w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have eq : t*(3*d k) + (3*row 0 w k + 2) = t*mass (bars w) d + w.length := by
    rw [← mass_row w 0 (bars w) (by omega)]
    nlinarith
  have slope : 3*d k = mass (bars w) d := by
    rcases lt_trichotomy (3*d k) (mass (bars w) d) with lo | s | hi
    · have p1 := Nat.mul_le_mul_left t (show 3*d k + 1 ≤ mass (bars w) d from lo)
      rw [Nat.mul_add,Nat.mul_one] at p1
      omega
    · exact s
    · have p1 := Nat.mul_le_mul_left t (show mass (bars w) d + 1 ≤ 3*d k from hi)
      rw [Nat.mul_add,Nat.mul_one] at p1
      omega
  rw [slope] at eq
  exact ⟨k,hk,hk',Nat.add_left_cancel eq,slope⟩

theorem force_slope (P : language G ⊆ language exampleG)
    (p : Takes G w S) (m : a ∈ S) (f : Plug G.rules a a d) :
    ∃ k, 1 ≤ k ∧ k < bars w ∧ 3*row 0 w k + 2 = w.length ∧
      3*d k = mass (bars w) d := by
  apply ray_slope
  intro t
  obtain ⟨v,_,g,b,c,_⟩ := p.many m f t
  exact ⟨v, P g.mem,b,c⟩

theorem two_coords (link : Link G.rules a a d) (ij : i ≠ j)
    (di : 0 < d i) (dj : 0 < d j) :
    d = d i • gap i + d j • gap j := by
  have fi : i = a.2.1 ∨ i = a.2.2 := by
    by_contra h
    exact (Nat.ne_of_gt di) (link.supp i (by omega))
  have fj : j = a.2.1 ∨ j = a.2.2 := by
    by_contra h
    exact (Nat.ne_of_gt dj) (link.supp j (by omega))
  funext k
  by_cases ki : k = i
  · simp [ki, gap, ij]
  by_cases kj : k = j
  · simp [kj, gap, ij.symm]
  simp [gap,ki,kj,link.supp k (by omega)]

theorem shape_loop (hn : 3 ≤ n) (hm : 0 < M) (hi : 1 ≤ i) (hin : i ≤ n)
    (hjn : j ≤ n) (ij : i ≠ j) (P : language G ⊆ language exampleG)
    (p : Takes G (base n M i) S) (m : a ∈ S) (link : Link G.rules a a d)
    (dj : 0 < d j) : 0 < d i ∧ d j = 2*d i ∧ d = d i • gap i + d j • gap j := by
  obtain ⟨_,b,len,c⟩ := base_spec hn hm hi hin
  obtain ⟨k,hk,hk',e,slope⟩ := force_slope P p m link.fill
  rw [b] at hk' slope
  have ki : k = i := by
    by_contra h
    have kn : k ≤ n := by omega
    have mn := Nat.mul_le_mul_right M hn
    simp [c,len,core,gap,h,kn,show k ≠ 0 by omega] at e
    omega
  subst k
  have lb : d j ≤ mass (n+1) d := Finset.single_le_sum (f := d)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have di : 0 < d i := by omega
  have sh := two_coords link ij di dj
  have mm : mass (n+1) d = d i + d j := by
    conv => lhs; rw [sh]
    rw [mass_add,mass_mul,mass_mul,mass_one (by omega),mass_one (by omega)]
    simp
  exact ⟨di,by omega,sh⟩

/-- Two test words can be grown to exactly the same profile. -/
def common (n M i j : ℕ) : Vec :=
  core n M + (2*((n-2)*M)) • gap i + (2*((n-2)*M)) • gap j

theorem common_symm (n M i j : ℕ) : common n M i j = common n M j i := by
  unfold common
  ac_rfl

def bound (G : EncCFG) (n : ℕ) := limit G.rules [.inr G.start] (n+1)

theorem inflate (hn : 3 ≤ n) (hm : 0 < M) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (ij : i ≠ j) (P : language G ⊆ language exampleG)
    (p : base n M i ∈ language G) (big : bound G n < 2*M-1)
    (div : ∀ r : ℕ, 0 < r → r ≤ bound G n → r ∣ M) :
    ∃ v S, Takes G v S ∧ bars v = n+1 ∧ row 0 v = common n M i j ∧
      ∃ a ∈ S, ∃ d, Link G.rules a a d ∧ 0 < d i ∧ d j = 2*d i ∧
        d = d i • gap i + d j • gap j := by
  obtain ⟨_,b,_,c⟩ := base_spec hn hm hi hin
  obtain ⟨ds,h⟩ := p
  obtain ⟨S,q⟩ := read_iff.mp h
  have g : Takes G (base n M i) S := ⟨_,q⟩
  have rj : row 0 (base n M i) j = 2*M-1 := by
    simp [c, core,gap,ij.symm,hjn,show j ≠ 0 by omega]
  obtain ⟨a,m,d,link,dj,ub⟩ := q.loop b.le (show j ≤ n+1 by omega) (by rw [rj]; exact big)
  obtain ⟨di,eq,sh⟩ := shape_loop hn hm hi hin hjn ij P g m link dj
  obtain ⟨t,et⟩ : d i ∣ (n-2)*M := dvd_mul_of_dvd_right (div _ di (by unfold bound; omega)) _
  obtain ⟨v,T,gt,bt,ct,st⟩ := g.many m link.fill t
  refine ⟨v,T,gt,bt.trans b,?_,a,st m,d,link,di,eq,sh⟩
  have mult : t • d = ((n-2)*M) • gap i + (2*((n-2)*M)) • gap j := by
    conv => lhs; rw [sh, smul_add, smul_smul, smul_smul, eq]
    rw [et, mul_comm t (d i), show t * (2*d i) = 2*(d i*t) from by ring]
  rw [ct,c,mult]
  unfold common
  rw [mul_smul (2 : ℕ) _ (gap i),two_smul]
  ac_rfl

theorem incompatible {b : Site} {e : Vec} (P : language G ⊆ language exampleG)
    (g : Takes G w S) (_ij : i ≠ j) (hi : i ≤ bars w) (hj : j ≤ bars w)
    (m : a ∈ S) (f : Link G.rules a a d) (di : 0 < d i) (dj : d j = 2*d i)
    (sd : d = d i • gap i + d j • gap j)
    (m' : b ∈ S) (f' : Link G.rules b b e) (ej : 0 < e j) (ei : e i = 2*e j)
    (se : e = e j • gap j + e i • gap i) : False := by
  have ray : ∀ t : ℕ, ∃ v ∈ language exampleG, bars v = bars w ∧
      row 0 v = t • (d + e) + row 0 w := by
    intro t
    obtain ⟨_,_,h,u,r,s⟩ := g.many m' f'.fill t
    obtain ⟨v,_,h',u',r',_⟩ := h.many (s m) f.fill t
    exact ⟨v,P h'.mem,u'.trans u,by rw [r',r,smul_add,add_assoc]⟩
  obtain ⟨k,_,_,_,slope⟩ := ray_slope ray
  have md : mass (bars w) d = 3*d i := by
    conv => lhs; rw [sd]
    rw [mass_add,mass_mul,mass_mul,mass_one hi,mass_one hj]
    omega
  have me : mass (bars w) e = 3*e j := by
    conv => lhs; rw [se]
    rw [mass_add,mass_mul,mass_mul,mass_one hj,mass_one hi]
    omega
  rw [mass_add,md,me,Pi.add_apply] at slope
  by_cases ki : k = i
  · subst k; omega
  by_cases kj : k = j
  · subst k; omega
  have z : d k = 0 := by simpa [gap,ki,kj] using congrFun sd k
  have z' : e k = 0 := by simpa [gap,ki,kj] using congrFun se k
  omega

theorem separate (hn : 3 ≤ n) (hm : 0 < M) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (ij : i ≠ j) (P : language G ⊆ language exampleG)
    (u : IsUnambiguous G) (p : base n M i ∈ language G) (q : base n M j ∈ language G)
    (big : bound G n < 2*M-1) (div : ∀ r : ℕ, 0 < r → r ≤ bound G n → r ∣ M) : False := by
  obtain ⟨w,S,g,b,c,a,m,d,f,di,dj,sd⟩ := inflate hn hm hi hin hj hjn ij P p big div
  obtain ⟨v,T,h,b',c',a',m',e,f',ej,ei,se⟩ := inflate hn hm hj hjn hi hin ij.symm P q big div
  have eq : w = v := row_total _ _ 0 (b.trans b'.symm)
    (by rw [c,c',common_symm]) (necessary (P g.mem)).1 (necessary (P h.mem)).1
  subst v
  obtain rfl := g.unique u h
  exact incompatible P g ij (by omega) (by omega) m f di dj sd m' f' ej ei se

theorem result : ¬ (∀ (G : EncCFG) (k : ℕ), ValidCFG G → IsKAmbiguous G k →
    ∃ (m : ℕ) (Gs : Fin m → EncCFG), (∀ i, ValidCFG (Gs i) ∧ IsUnambiguous (Gs i)) ∧
      language G = ⋃ i, language (Gs i)) := by
  intro h
  obtain ⟨m,F,ok,eq⟩ := h exampleG 2 valid two_ambiguous
  let n := m+3
  have hn : 3 ≤ n := by omega
  let B := Finset.univ.sup (fun k => bound (F k) n)
  let M := (B+2).factorial
  have large : B+2 ≤ M := Nat.self_le_factorial _
  have hm : 0 < M := by omega
  have all : ∀ i : Fin n, ∃ k, base n M (i.val+1) ∈ language (F k) := by
    intro i
    have p := (base_spec hn hm (show 1 ≤ i.val+1 by omega) (by omega)).1
    rw [eq] at p
    exact Set.mem_iUnion.mp p
  choose k p using all
  have inj : Function.Injective k := by
    intro i j e
    by_contra ne
    have ub : bound (F (k i)) n ≤ B := Finset.le_sup
      (f := fun a => bound (F a) n) (Finset.mem_univ (k i))
    have sub : language (F (k i)) ⊆ language exampleG := by
      rw [eq]
      exact Set.subset_iUnion (fun a => language (F a)) (k i)
    exact separate hn hm (by omega) (by omega) (by omega) (by omega)
      (show i.val+1 ≠ j.val+1 by omega) sub (ok (k i)).2 (p i) (by rw [e]; exact p j)
      (by omega) (fun r hr hr' => Nat.dvd_factorial hr (by omega))
  have impossible := Fintype.card_le_of_injective k inj
  simp [n] at impossible

end
end Blocks
end OMA.S_finitely_ambiguous_cfl_union_ucfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_finitely_ambiguous_cfl_union_ucfl.main) := by
  exact OMA.S_finitely_ambiguous_cfl_union_ucfl.Blocks.result

