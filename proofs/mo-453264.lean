import OMAStatements.S_mo_453264

open OMA.S_mo_453264 Ordinal

def Term.ren (f : ℕ → ℕ) : Term → Term
  | .var n => .var (f n)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (Term.ren f s) (Term.ren f t)
  | .mul s t => .mul (Term.ren f s) (Term.ren f t)

def Term.sb (g : ℕ → Term) : Term → Term
  | .var n => g n
  | .zero => .zero
  | .one => .one
  | .add s t => .add (Term.sb g s) (Term.sb g t)
  | .mul s t => .mul (Term.sb g s) (Term.sb g t)

def liftS (g : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | n + 1 => Term.ren Nat.succ (g n)

def Form.sb : (ℕ → Term) → Form → Form
  | g, .eq s t => .eq (Term.sb g s) (Term.sb g t)
  | g, .lt s t => .lt (Term.sb g s) (Term.sb g t)
  | g, .mem t => .mem (Term.sb g t)
  | g, .neg p => .neg (Form.sb g p)
  | g, .conj p q => .conj (Form.sb g p) (Form.sb g q)
  | g, .ex p => .ex (Form.sb (liftS g) p)

def Form.rel (q : Form) : Form → Form
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .mem t => Form.sb (fun _ => t) q
  | .neg p => .neg (Form.rel q p)
  | .conj p r => .conj (Form.rel q p) (Form.rel q r)
  | .ex p => .ex (Form.rel q p)

lemma val_ren (f : ℕ → ℕ) (e : ℕ → ℝ) (t : Term) :
    (Term.ren f t).val e = t.val (fun n => e (f n)) := by
  induction t <;> simp [Term.ren, Term.val, *]

lemma val_sb (g : ℕ → Term) (e : ℕ → ℝ) (t : Term) :
    (Term.sb g t).val e = t.val (fun n => (g n).val e) := by
  induction t <;> simp [Term.sb, Term.val, *]

lemma sat_sb (A : Set ℝ) (p : Form) : ∀ (g : ℕ → Term) (e : ℕ → ℝ),
    Sat A (Form.sb g p) e ↔ Sat A p (fun n => (g n).val e) := by
  induction p with
  | eq s t => intro g e; simp only [Form.sb, Sat, val_sb]
  | lt s t => intro g e; simp only [Form.sb, Sat, val_sb]
  | mem t => intro g e; simp only [Form.sb, Sat, val_sb]
  | neg p ih => intro g e; simp only [Form.sb, Sat, ih]
  | conj p q ih1 ih2 => intro g e; simp only [Form.sb, Sat, ih1, ih2]
  | ex p ih =>
    intro g e
    simp only [Form.sb, Sat, ih]
    refine exists_congr fun x => ?_
    have : (fun n => (liftS g n).val (cons x e)) = cons x (fun n => (g n).val e) := by
      funext n
      cases n with
      | zero => rfl
      | succ n => simp only [liftS, val_ren, cons]
    rw [this]

lemma sat_rel (A : Set ℝ) (q p : Form) : ∀ e : ℕ → ℝ,
    Sat A (Form.rel q p) e ↔ Sat (defines q A) p e := by
  induction p with
  | eq s t => intro e; simp only [Form.rel, Sat]
  | lt s t => intro e; simp only [Form.rel, Sat]
  | mem t => intro e; simp only [Form.rel, Sat, sat_sb]; rfl
  | neg p ih => intro e; simp only [Form.rel, Sat, ih]
  | conj p r ih1 ih2 => intro e; simp only [Form.rel, Sat, ih1, ih2]
  | ex p ih => intro e; simp only [Form.rel, Sat, ih]

/- order types -/
lemma hasType_iff (X : Type) [LinearOrder X] [WellFoundedLT X] (a : Ordinal.{0}) :
    Nonempty (a.ToType ≃o X) ↔ typeLT X = a := by
  constructor
  · rintro ⟨f⟩
    rw [← type_toType a]
    exact (type_eq.2 ⟨f.toRelIsoLT⟩).symm
  · intro h
    rw [← type_toType a] at h
    obtain ⟨f⟩ := type_eq.1 h
    exact ⟨OrderIso.ofRelIsoLT f.symm⟩

lemma wf_of_hasType {A : Set ℝ} {a : Ordinal.{0}} (h : HasType A a) : WellFoundedLT A := by
  obtain ⟨f⟩ := h
  exact ⟨(f.symm.toRelIsoLT.toRelEmbedding).wellFounded wellFounded_lt⟩

lemma hasType_of_strictMono {X : Type} [LinearOrder X] [WellFoundedLT X] {a : Ordinal.{0}}
    (ha : typeLT X = a) {S : Set ℝ} (f : X → ℝ) (hf : StrictMono f) (hS : Set.range f = S) :
    HasType S a := by
  obtain ⟨e⟩ := (hasType_iff X a).2 ha
  exact ⟨e.trans ((StrictMono.orderIso f hf).trans (OrderIso.setCongr _ _ hS))⟩

/- the compression of the line into the unit interval -/
def R (x y : ℝ) : Prop := 0 < y ∧ y < 1 ∧ x * y + 1 = x * y * y + y + y

lemma R_exists (x : ℝ) : ∃ y, R x y := by
  have hc : Continuous (fun y : ℝ => x * y + 1 - (x * y * y + y + y)) := by fun_prop
  have h := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (x * 1 + 1 - (x * 1 * 1 + 1 + 1)) (x * 0 + 1 - (x * 0 * 0 + 0 + 0)) := by
    constructor <;> ring_nf <;> norm_num
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := h h0
  simp only at hy
  refine ⟨y, lt_of_le_of_ne hy0 ?_, lt_of_le_of_ne hy1 ?_, by linarith⟩
  · rintro rfl
    norm_num at hy
  · rintro rfl
    ring_nf at hy
    norm_num at hy

lemma R_mono {x x' y y' : ℝ} (h : R x y) (h' : R x' y') (hx : x < x') : y < y' := by
  obtain ⟨y0, y1, e⟩ := h
  obtain ⟨y0', y1', e'⟩ := h'
  by_contra hc
  push Not at hc
  have key : ∀ z w : ℝ, 0 < z → z < 1 → w * z + 1 = w * z * z + z + z → w = 1 / (1 - z) - 1 / z := by
    intro z w hz hz1 hw
    have h1 : (1 - z) ≠ 0 := by intro h; linarith
    have h2 : z ≠ 0 := ne_of_gt hz
    field_simp
    linear_combination hw
  rw [key y x y0 y1 e, key y' x' y0' y1' e'] at hx
  have a1 : 1 / (1 - y') ≤ 1 / (1 - y) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have a2 : 1 / y ≤ 1 / y' := one_div_le_one_div_of_le y0' hc
  linarith

noncomputable def g (x : ℝ) : ℝ := (R_exists x).choose
lemma g_spec (x : ℝ) : R x (g x) := (R_exists x).choose_spec
lemma g_mono : StrictMono g := fun _ _ h => R_mono (g_spec _) (g_spec _) h
lemma g_pos (x : ℝ) : 0 < g x := (g_spec x).1
lemma g_lt (x : ℝ) : g x < 1 := (g_spec x).2.1
lemma R_iff (x y : ℝ) : R x y ↔ y = g x := by
  constructor
  · intro h
    have hu : ∀ z w : ℝ, 0 < z → z < 1 → x * z + 1 = x * z * z + z + z → R x w → w ≤ z := by
      intro z w hz hz1 hzz hw
      by_contra hc
      push Not at hc
      obtain ⟨w0, w1, ew⟩ := hw
      have h1 : x * (z * (1 - z)) = z + z - 1 := by linear_combination hzz
      have h2 : x * (w * (1 - w)) = w + w - 1 := by linear_combination ew
      have h3 : (w - z) * (z * w + (1 - z) * (1 - w)) = 0 := by
        linear_combination (w * (1 - w)) * h1 - (z * (1 - z)) * h2
      have h4 : 0 < (w - z) * (z * w + (1 - z) * (1 - w)) := by
        apply mul_pos (by linarith)
        have : 0 < z * w := mul_pos hz w0
        have : 0 < (1 - z) * (1 - w) := mul_pos (by linarith) (by linarith)
        linarith
      linarith
    have h' := g_spec x
    exact le_antisymm (hu _ _ h'.1 h'.2.1 h'.2.2 h) (hu _ _ h.1 h.2.1 h.2.2 h')
  · rintro rfl
    exact g_spec x

/- formulas -/
def v (n : ℕ) : Term := .var n
def disj (p q : Form) : Form := .neg (.conj (.neg p) (.neg q))
lemma sat_disj (A : Set ℝ) (p q : Form) (e : ℕ → ℝ) : Sat A (disj p q) e ↔ Sat A p e ∨ Sat A q e := by
  simp only [disj, Sat]; tauto

/- var j = g (var i) -/
def G (i j : ℕ) : Form :=
  .conj (.lt .zero (v j)) (.conj (.lt (v j) .one)
    (.eq (.add (.mul (v i) (v j)) .one) (.add (.add (.mul (.mul (v i) (v j)) (v j)) (v j)) (v j))))
lemma sat_G (A : Set ℝ) (i j : ℕ) (e : ℕ → ℝ) : Sat A (G i j) e ↔ e j = g (e i) := by
  rw [← R_iff]
  simp only [G, v, Sat, Term.val, R]

def at_ (i : ℕ) (p : Form) : Form := Form.sb (fun _ => .var i) p
lemma sat_at (A : Set ℝ) (i : ℕ) (p : Form) (e : ℕ → ℝ) : Sat A (at_ i p) e ↔ e i ∈ defines p A := by
  unfold at_
  rw [sat_sb]
  rfl

def num : ℕ → Term
  | 0 => .zero
  | n + 1 => .add (num n) .one
lemma val_num (n : ℕ) (e : ℕ → ℝ) : (num n).val e = n := by
  induction n with
  | zero => simp [num, Term.val]
  | succ n ih => simp [num, Term.val, ih]

def constF : ℕ → Form
  | 0 => .lt .zero .zero
  | m + 1 => disj (constF m) (.eq (v 0) (num m))
lemma defines_const (A : Set ℝ) (m : ℕ) :
    defines (constF m) A = Set.range (fun i : Fin m => ((i : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    ext x
    simp [defines, constF, Sat, Term.val]
  | succ m ih =>
    ext x
    have h : x ∈ defines (constF (m + 1)) A ↔ x ∈ defines (constF m) A ∨ x = m := by
      simp only [defines, Set.mem_setOf_eq, constF, sat_disj, Sat, v, Term.val, val_num]
    rw [h, ih]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, rfl⟩
      · exact ⟨Fin.last m, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr rfl

lemma ord_const (m : ℕ) : Ordinator (fun _ => (m : Ordinal.{0})) := by
  refine ⟨constF m, fun a A _ => ?_⟩
  rw [defines_const]
  refine hasType_of_strictMono (X := Fin m) ?_ (fun i => ((i : ℕ) : ℝ)) ?_ rfl
  · exact type_fin m
  · intro i j h
    exact Nat.cast_lt.2 h

lemma ord_id : Ordinator (fun a => a) := by
  refine ⟨.mem (v 0), fun a A h => ?_⟩
  have : defines (.mem (v 0)) A = A := by
    ext x
    rfl
  rw [this]
  exact h

lemma ord_comp {F H} (hF : Ordinator F) (hH : Ordinator H) : Ordinator (fun a => F (H a)) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hH
  refine ⟨Form.rel q p, fun a A h => ?_⟩
  have : defines (Form.rel q p) A = defines p (defines q A) := by
    ext x
    exact sat_rel A q p _
  rw [this]
  exact hp _ _ (hq _ _ h)

def compF (p : Form) : Form := .ex (.conj (at_ 0 p) (G 0 1))
lemma defines_comp (p : Form) (A : Set ℝ) : defines (compF p) A = g '' defines p A := by
  ext y
  simp only [defines, Set.mem_setOf_eq, compF, Sat, sat_at, sat_G, cons, Set.mem_image]
  exact exists_congr fun x => and_congr Iff.rfl eq_comm

def shiftF (p : Form) : Form := .ex (.conj (at_ 0 p) (.eq (v 1) (.add (v 0) .one)))
lemma defines_shift (p : Form) (A : Set ℝ) : defines (shiftF p) A = (· + 1) '' defines p A := by
  ext y
  simp only [defines, Set.mem_setOf_eq, shiftF, Sat, sat_at, cons, v, Term.val, Set.mem_image]
  exact exists_congr fun x => and_congr Iff.rfl eq_comm

lemma ord_add {F H} (hF : Ordinator F) (hH : Ordinator H) : Ordinator (fun a => F a + H a) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hH
  refine ⟨disj (compF p) (shiftF (compF q)), fun a A h => ?_⟩
  have h1 := hp a A h
  have h2 := hq a A h
  have w1 := wf_of_hasType h1
  have w2 := wf_of_hasType h2
  set B := defines p A with hB
  set C := defines q A with hC
  have t1 := (hasType_iff B _).1 h1
  have t2 := (hasType_iff C _).1 h2
  let f : B ⊕ₗ C → ℝ := fun z => Sum.elim (fun b : B => g b) (fun c : C => g c + 1) (ofLex z)
  have : WellFoundedLT (B ⊕ₗ C) := ⟨(Sum.lex_wf wellFounded_lt wellFounded_lt :
    WellFounded (Sum.Lex ((· < ·) : B → B → Prop) ((· < ·) : C → C → Prop)))⟩
  refine hasType_of_strictMono (X := B ⊕ₗ C) ?_ f ?_ ?_
  · show type (Sum.Lex ((· < ·) : B → B → Prop) ((· < ·) : C → C → Prop)) = _
    rw [type_sum_lex, t1, t2]
  · intro x y hxy
    obtain ⟨x, rfl⟩ : ∃ x', x = toLex x' := ⟨ofLex x, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = toLex y' := ⟨ofLex y, rfl⟩
    rcases x with x | x <;> rcases y with y | y
    · have h' : x < y := Sum.Lex.inl_lt_inl_iff.1 hxy
      exact g_mono (show (x : ℝ) < y from h')
    · show g x < g y + 1
      have := g_lt x
      have := g_pos y
      linarith
    · exact absurd (show toLex (Sum.inr x : B ⊕ C) < toLex (Sum.inl y : B ⊕ C) from hxy) Sum.Lex.not_inr_lt_inl
    · show g x + 1 < g y + 1
      have : x < y := Sum.Lex.inr_lt_inr_iff.1 (show toLex (Sum.inr x : B ⊕ C) < toLex (Sum.inr y : B ⊕ C) from hxy)
      have := g_mono (show (x : ℝ) < y from this)
      linarith
  · ext z
    have hz : z ∈ defines (disj (compF p) (shiftF (compF q))) A ↔
        z ∈ g '' B ∨ z ∈ (· + 1) '' (g '' C) := by
      have : z ∈ defines (disj (compF p) (shiftF (compF q))) A ↔
          z ∈ defines (compF p) A ∨ z ∈ defines (shiftF (compF q)) A := sat_disj _ _ _ _
      rw [this, defines_comp, defines_shift, defines_comp]
    rw [hz]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x', x = toLex x' := ⟨ofLex x, rfl⟩
      rcases x with x | x
      · exact Or.inl ⟨x, x.2, rfl⟩
      · exact Or.inr ⟨g x, ⟨x, x.2, rfl⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨toLex (Sum.inl ⟨x, hx⟩), rfl⟩
      · exact ⟨toLex (Sum.inr ⟨x, hx⟩), rfl⟩

/- S is the compressed outer set with the sentinel 1 -/
def sent (p : Form) : Form := disj (compF p) (.eq (v 0) .one)
lemma defines_sent (p : Form) (A : Set ℝ) (x : ℝ) :
    x ∈ defines (sent p) A ↔ x ∈ g '' defines p A ∨ x = 1 := by
  have : x ∈ defines (sent p) A ↔ x ∈ defines (compF p) A ∨ x = 1 := by
    simp only [defines, Set.mem_setOf_eq, sent, sat_disj, Sat, v, Term.val]
  rw [this, defines_comp]

/- variables inside the three quantifiers: 0 is d, 1 is b', 2 is b, 3 and above is the point z -/
def mulF (p q : Form) : Form :=
  .ex (.ex (.ex
    (.conj (at_ 2 (compF p))
    (.conj (at_ 1 (sent p))
    (.conj (.lt (v 2) (v 1))
    (.conj (.neg (.ex (.conj (at_ 0 (sent p)) (.conj (.lt (v 3) (v 0)) (.lt (v 0) (v 2))))))
    (.conj (at_ 0 (compF q))
      (.eq (.add (v 3) (.mul (v 2) (v 0))) (.add (v 2) (.mul (v 1) (v 0))))
    ))))))) 

lemma defines_mul (p q : Form) (A : Set ℝ) (z : ℝ) :
    z ∈ defines (mulF p q) A ↔ ∃ b b' d : ℝ, b ∈ g '' defines p A ∧
      b' ∈ defines (sent p) A ∧ b < b' ∧
      (¬ ∃ m, m ∈ defines (sent p) A ∧ b < m ∧ m < b') ∧
      d ∈ g '' defines q A ∧ z + b * d = b + b' * d := by
  show Sat A (mulF p q) (fun _ => z) ↔ _
  simp only [mulF, Sat, sat_at, cons, v, Term.val, defines_comp]

lemma ord_mul {F H} (hF : Ordinator F) (hH : Ordinator H) : Ordinator (fun a => F a * H a) := by
  obtain ⟨q, hq⟩ := hF
  obtain ⟨p, hp⟩ := hH
  refine ⟨mulF p q, fun a A h => ?_⟩
  have h1 := hp a A h
  have h2 := hq a A h
  have w1 := wf_of_hasType h1
  have w2 := wf_of_hasType h2
  set B := defines p A with hB
  set C := defines q A with hC
  have t1 := (hasType_iff B _).1 h1
  have t2 := (hasType_iff C _).1 h2
  have nxt : ∀ b : B, ∃ b' : ℝ, b' ∈ defines (sent p) A ∧ g b < b' ∧
      ∀ m ∈ defines (sent p) A, g b < m → b' ≤ m := by
    intro b
    by_cases hb : ∃ c : B, b < c
    · obtain ⟨c, hc, hmin⟩ := wellFounded_lt.has_min {c : B | b < c} hb
      refine ⟨g c, (defines_sent _ _ _).2 (Or.inl ⟨c, c.2, rfl⟩), g_mono hc, fun m hm hbm => ?_⟩
      rcases (defines_sent _ _ _).1 hm with ⟨d, hd, rfl⟩ | rfl
      · have hbd : b < (⟨d, hd⟩ : B) := g_mono.lt_iff_lt.1 hbm
        have : c ≤ ⟨d, hd⟩ := not_lt.1 (hmin _ hbd)
        exact g_mono.monotone this
      · exact (g_lt _).le
    · refine ⟨1, (defines_sent _ _ _).2 (Or.inr rfl), g_lt _, fun m hm hbm => ?_⟩
      rcases (defines_sent _ _ _).1 hm with ⟨d, hd, rfl⟩ | rfl
      · exact absurd ⟨(⟨d, hd⟩ : B), g_mono.lt_iff_lt.1 hbm⟩ hb
      · exact le_rfl
  choose n hn1 hn2 hn3 using nxt
  let f : B ×ₗ C → ℝ := fun x =>
    g (ofLex x).1 + (n (ofLex x).1 - g (ofLex x).1) * g (ofLex x).2
  have : WellFoundedLT (B ×ₗ C) := ⟨(WellFounded.prod_lex wellFounded_lt wellFounded_lt :
    WellFounded (Prod.Lex ((· < ·) : B → B → Prop) ((· < ·) : C → C → Prop)))⟩
  have bounds : ∀ (b : B) (c : C), g b < g b + (n b - g b) * g c ∧ g b + (n b - g b) * g c < n b := by
    intro b c
    have h0 : 0 < n b - g b := by have := hn2 b; linarith
    have h1 := mul_pos h0 (g_pos c)
    have h2 : (n b - g b) * g c < (n b - g b) * 1 := mul_lt_mul_of_pos_left (g_lt c) h0
    constructor <;> linarith
  refine hasType_of_strictMono (X := B ×ₗ C) ?_ f ?_ ?_
  · show type (Prod.Lex ((· < ·) : B → B → Prop) ((· < ·) : C → C → Prop)) = _
    rw [type_prod_lex, t1, t2]
  · intro x y hxy
    rcases Prod.Lex.lt_iff.1 hxy with h | ⟨h, h'⟩
    · have hle : n (ofLex x).1 ≤ g (ofLex y).1 :=
        hn3 _ _ ((defines_sent _ _ _).2 (Or.inl ⟨_, (ofLex y).1.2, rfl⟩)) (g_mono h)
      exact lt_of_lt_of_le (bounds _ _).2 (hle.trans (bounds _ _).1.le)
    · show g (ofLex x).1 + _ < g (ofLex y).1 + _
      rw [h]
      have h0 : 0 < n (ofLex y).1 - g (ofLex y).1 := by have := hn2 (ofLex y).1; linarith
      have : g (ofLex x).2 < g (ofLex y).2 := g_mono h'
      have := mul_lt_mul_of_pos_left this h0
      linarith
  · ext z
    rw [defines_mul]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨g (ofLex x).1, n (ofLex x).1, g (ofLex x).2, ⟨_, (ofLex x).1.2, rfl⟩, hn1 _, hn2 _,
        ?_, ⟨_, (ofLex x).2.2, rfl⟩, ?_⟩
      · rintro ⟨m, hm, h3, h4⟩
        exact absurd (hn3 _ m hm h3) (not_le.2 h4)
      · show g (ofLex x).1 + (n (ofLex x).1 - g (ofLex x).1) * g (ofLex x).2 + _ = _
        ring
    · rintro ⟨b, b', d, ⟨x, hx, rfl⟩, hb', hlt, hno, ⟨y, hy, rfl⟩, he⟩
      have e : n ⟨x, hx⟩ = b' := by
        refine le_antisymm (hn3 _ _ hb' hlt) (not_lt.1 fun h => hno ⟨n ⟨x, hx⟩, hn1 ⟨x, hx⟩, hn2 ⟨x, hx⟩, h⟩)
      refine ⟨toLex (⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
      show g x + (n ⟨x, hx⟩ - g x) * g y = z
      rw [e]
      linear_combination -he

lemma ord_pow (n : ℕ) : Ordinator (fun a => a ^ n) := by
  induction n with
  | zero => simpa using ord_const 1
  | succ n ih =>
    have := ord_mul ih ord_id
    simpa only [pow_succ] using this

noncomputable def P : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  | 0, _, _ => 0
  | n + 1, o, a => a ^ n * (o / omega0 ^ n) + P n (o % omega0 ^ n) a

lemma om_ne (n : ℕ) : (omega0 : Ordinal.{0}) ^ n ≠ 0 := pow_ne_zero _ omega0_ne_zero

lemma quot_nat {n : ℕ} {o : Ordinal.{0}} (h : o < omega0 ^ (n + 1)) :
    ∃ k : ℕ, o / omega0 ^ n = k := by
  apply lt_omega0.1
  rw [div_lt (om_ne n), ← pow_succ]
  exact h

lemma P_main (n : ℕ) : (∀ o < omega0 ^ n, Ordinator (P n o) ∧ ∀ a, omega0 ≤ a → P n o a < a ^ n) ∧
    (∀ o o' : Ordinal.{0}, o < o' → o' < omega0 ^ n → ∀ a, omega0 ≤ a → P n o a < P n o' a) := by
  induction n with
  | zero =>
    constructor
    · intro o _
      have : P 0 o = fun _ => ((0 : ℕ) : Ordinal) := by funext a; simp [P]
      refine ⟨this ▸ ord_const 0, fun a _ => ?_⟩
      simp [P]
    · intro o o' h h'
      rw [pow_zero, Order.lt_one_iff] at h'
      exact absurd (h' ▸ h) not_lt_zero
  | succ n ih =>
    have hr : ∀ o : Ordinal.{0}, o % omega0 ^ n < omega0 ^ n := fun o => mod_lt _ (om_ne n)
    have step : ∀ o < omega0 ^ (n + 1), ∀ a, omega0 ≤ a →
        P (n + 1) o a < a ^ n * (o / omega0 ^ n + 1) := by
      intro o _ a ha
      rw [mul_add_one]
      exact add_lt_add_right ((ih.1 _ (hr o)).2 a ha) _
    constructor
    · intro o ho
      obtain ⟨k, hk⟩ := quot_nat ho
      constructor
      · have h1 := ord_add (ord_mul (ord_pow n) (ord_const k)) (ih.1 _ (hr o)).1
        have : P (n + 1) o = fun a => a ^ n * (k : Ordinal) + P n (o % omega0 ^ n) a := by
          funext a; simp [P, hk]
        rw [this]
        exact h1
      · intro a ha
        refine lt_of_lt_of_le (step o ho a ha) ?_
        rw [pow_succ]
        refine mul_le_mul_right (le_trans ?_ ha) _
        rw [hk]
        exact_mod_cast (natCast_lt_omega0 (k + 1)).le
    · intro o o' h h' a ha
      have ho := h.trans h'
      have hq : o / omega0 ^ n ≤ o' / omega0 ^ n := by
        rw [le_div (om_ne n)]
        exact (mul_div_le _ _).trans h.le
      rcases hq.lt_or_eq with hlt | heq
      · refine lt_of_lt_of_le (step o ho a ha) (le_trans ?_ (le_self_add (α := Ordinal) (b := P n (o' % omega0 ^ n) a)))
        exact mul_le_mul_right (Order.add_one_le_of_lt hlt) _
      · have hrr : o % omega0 ^ n < o' % omega0 ^ n := by
          have e1 := div_add_mod o (omega0 ^ n)
          have e2 := div_add_mod o' (omega0 ^ n)
          rw [← e1, ← e2, heq] at h
          exact (add_lt_add_iff_left _).1 h
        show a ^ n * _ + _ < a ^ n * _ + _
        rw [heq]
        exact add_lt_add_right (ih.2 _ _ hrr (hr o') a ha) _

lemma P_stable {n : ℕ} {o : Ordinal.{0}} (h : o < omega0 ^ n) (m : ℕ) (hm : n ≤ m) : P m o = P n o := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h' : o < omega0 ^ m := lt_of_lt_of_le h (pow_le_pow_right' (one_lt_omega0.le) hm)
    funext a
    show a ^ m * (o / omega0 ^ m) + P m (o % omega0 ^ m) a = _
    rw [div_eq_zero_of_lt h', mod_eq_of_lt h', mul_zero, zero_add, ih]

lemma exists_pow {o : Ordinal.{0}} (h : o < omega0 ^ (omega0 : Ordinal.{0})) : ∃ n : ℕ, o < omega0 ^ n := by
  obtain ⟨c, hc, ho⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 h
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc
  exact ⟨n, by rwa [opow_natCast] at ho⟩

theorem OMA.solution : type_of% @OMA.S_mo_453264.main := by
  classical
  refine ⟨?_, ord_id, ord_const, fun F G => ord_add, fun F G => ord_mul, fun F G => ord_comp, ord_pow, ?_⟩
  · intro a ha
    have : Countable a.ToType := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, ← Order.lt_succ_iff, Cardinal.succ_aleph0,
        ← Cardinal.lt_ord, Cardinal.ord_aleph]
      exact ha
    obtain ⟨f⟩ := Order.embedding_from_countable_to_dense a.ToType ℝ
    exact ⟨Set.range f, ⟨StrictMono.orderIso f f.strictMono⟩⟩
  · let N : Ordinal.{0} → ℕ := fun o => if h : ∃ n : ℕ, o < omega0 ^ n then h.choose else 0
    have hN : ∀ o < omega0 ^ (omega0 : Ordinal.{0}), o < omega0 ^ (N o) := by
      intro o ho
      have h := exists_pow ho
      simp only [N, dif_pos h]
      exact h.choose_spec
    refine ⟨fun o => P (N o) o, fun o ho => ((P_main _).1 o (hN o ho)).1, fun o o' h h' a ha => ?_⟩
    have ho := h.trans h'
    have e1 := P_stable (hN o ho) (max (N o) (N o')) (le_max_left _ _)
    have e2 := P_stable (hN o' h') (max (N o) (N o')) (le_max_right _ _)
    show P (N o) o a < P (N o') o' a
    rw [← e1, ← e2]
    refine (P_main _).2 o o' h (lt_of_lt_of_le (hN o' h') ?_) a ha
    exact pow_le_pow_right' (one_lt_omega0.le) (le_max_right _ _)
